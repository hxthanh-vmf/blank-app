import time
from fractions import Fraction
from math import gcd
import math
from functools import reduce

# ---------- utilities ----------
def lcm(a, b):
    return a * b // gcd(a, b)

def lcm_list(arr):
    return reduce(lcm, arr, 1)

# ---------- Step 1: DP compute S_n ----------
def compute_S_dp(coeffs, N):
    dp = [0] * (N + 1)
    dp[0] = 1
    for a in coeffs:
        for i in range(a, N + 1):
            dp[i] += dp[i - a]
    return dp

# ---------- Bernoulli / Q helpers ----------
def binom(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    result = 1
    for i in range(1, k + 1):
        result = result * (n - k + i) // i
    return result

def compute_bernoulli(up_to):
    if up_to < 0:
        return []
    B = [Fraction(0) for _ in range(up_to + 1)]
    B[0] = Fraction(1)
    for m in range(1, up_to + 1):
        s = Fraction(0)
        for kk in range(m):
            s += B[kk] * Fraction(binom(m + 1, kk))
        B[m] = -s / Fraction(m + 1)
    B[1] = Fraction(1, 2)
    return B

def compute_linear_coeff(m, a, B):
    if m < 3:
        return Fraction(1) if m == 2 else Fraction(0)
    N = m - 2
    p = [0] * (N + 1)
    for j in range(1, N + 1):
        p[j] = sum(x**j for x in a)
    g = [Fraction(0)] * (N + 1)
    if N >= 1:
        g[1] = Fraction(1, 2)
    for j in range(2, N + 1):
        g[j] = -B[j] / Fraction(math.factorial(j))
    h = [Fraction(0)] * (N + 1)
    h[0] = Fraction(1)
    for k in range(1, N + 1):
        s = Fraction(0)
        for j in range(1, k + 1):
            s += g[j] * p[j] * h[k - j]
        h[k] = s / Fraction(k)
    return h[N]

_Q_cache = {}

def get_Q_poly(m, a, B):
    key = (m, tuple(sorted(a)))
    if key in _Q_cache:
        return _Q_cache[key]
    if m == 2:
        res = [Fraction(0), Fraction(1)]
        _Q_cache[key] = res
        return res
    prev = get_Q_poly(m - 1, a, B)
    integ = [Fraction(0) for _ in range(m)]
    for i in range(1, m):
        integ[i] = prev[i - 1] / Fraction(i)
    lin = compute_linear_coeff(m, a, B)
    integ[1] += lin
    _Q_cache[key] = integ
    return integ

def poly_to_string(coeffs, var="n"):
    terms = []
    for d, c in enumerate(coeffs):
        if c == 0:
            continue
        if d == 0:
            terms.append(str(c))
        elif d == 1:
            if c == 1:
                terms.append(var)
            elif c == -1:
                terms.append(f"-{var}")
            else:
                terms.append(f"{c}*{var}")
        else:
            if c == 1:
                terms.append(f"{var}^{d}")
            elif c == -1:
                terms.append(f"-{var}^{d}")
            else:
                terms.append(f"{c}*{var}^{d}")
    if not terms:
        return "0"
    terms.reverse()
    s = " + ".join(terms)
    return s.replace("+ -", "- ")

def eval_Q(Q_coeffs, n):
    res = Fraction(0)
    power = Fraction(1)
    nn = Fraction(n)
    for c in Q_coeffs:
        res += c * power
        power *= nn
    return res

def get_G_base_function(k, Q_coeffs, P):
    P_f = Fraction(P)
    def G_base(n):
        res = Fraction(0)
        power = Fraction(1)
        nn_f = Fraction(n)
        for qc in Q_coeffs:
            res += qc * power
            power *= nn_f
        return res / P_f
    return G_base

# ============================================================
#  AUTO-PATTERN RULES (UNIVERSAL ENGINE)
# ============================================================

def scale_1(a, p, j, k):
    sub = [x for x in a if x % p == 0]
    if len(sub) != j:
        j = len(sub)
    prod_sub = reduce(lambda x, y: x * y, sub, 1)
    alpha = (k - j) // (p - 1)
    return prod_sub * (p ** alpha)

def mu(n):
    if n == 1:
        return 1
    p = 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            if (n // d) % d == 0:
                return 0
            p += 1
            n //= d
        d += 1
    if n > 1:
        p += 1
    return -1 if p % 2 != 0 else 1

def ramanujan_sum(m, k):
    g = math.gcd(m, abs(k))
    s = 0
    for d in range(1, g + 1):
        if g % d == 0:
            s += d * mu(m // d)
    return s

def poly_div(N, D):
    if not D or all(x == 0 for x in D):
        raise ZeroDivisionError
    d_deg = len(D) - 1
    while d_deg > 0 and D[d_deg] == 0:
        d_deg -= 1
    n_deg = len(N) - 1
    while n_deg > 0 and N[n_deg] == 0:
        n_deg -= 1
    if n_deg < d_deg:
        return [Fraction(0)], list(N)
    Q = [Fraction(0)] * (n_deg - d_deg + 1)
    R = list(N)
    for i in range(n_deg - d_deg, -1, -1):
        lead = R[i + d_deg] / D[d_deg]
        Q[i] = lead
        for j in range(d_deg + 1):
            R[i + j] -= lead * D[j]
    while len(R) > 1 and R[-1] == 0:
        R.pop()
    return Q, R

def get_cyclotomic_poly(m):
    def poly_mul(A, B):
        res = [Fraction(0)] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                res[i+j] += a * b
        return res
    num, den = [Fraction(1)], [Fraction(1)]
    for d in range(1, m + 1):
        if m % d == 0:
            moebius = mu(m // d)
            term = [Fraction(0)] * (d + 1)
            term[0], term[d] = Fraction(-1), Fraction(1)
            if moebius == 1:
                num = poly_mul(num, term)
            elif moebius == -1:
                den = poly_mul(den, term)
    Q, _ = poly_div(num, den)
    return Q

def get_inverse_poly(u, Phi_m):
    N = [Fraction(0)] * (u + 1)
    N[0], N[u] = Fraction(1), Fraction(-1)
    old_r, r = list(Phi_m), list(N)
    old_t, t = [Fraction(0)], [Fraction(1)]
    while len(r) > 1 or r[0] != 0:
        Q, remainder = poly_div(old_r, r)
        old_r, r = r, remainder
        Qt = [Fraction(0)] * (len(Q) + len(t) - 1)
        for i in range(len(Q)):
            for j in range(len(t)):
                Qt[i+j] += Q[i]*t[j]
        new_t = [old_t[i] if i < len(old_t) else Fraction(0) for i in range(max(len(old_t), len(Qt)))]
        for i in range(len(Qt)):
            new_t[i] -= Qt[i]
        while len(new_t) > 1 and new_t[-1] == 0:
            new_t.pop()
        old_t, t = t, new_t
    return [x / old_r[0] for x in old_t]

def get_shift_constants(non_mults, max_layer):
    if max_layer <= 0:
        return [Fraction(1)]
    B = compute_bernoulli(max_layer)
    B[1] = Fraction(-1, 2)
    P = [Fraction(0)] * (max_layer + 1)
    for n in range(1, max_layer + 1):
        sigma_n = sum(u**n for u in non_mults)
        P[n] = B[n] * Fraction(sigma_n, n * math.factorial(n))
    E = [Fraction(0)] * (max_layer + 1)
    E[0] = Fraction(1)
    for k in range(1, max_layer + 1):
        s = Fraction(0)
        for i in range(1, k + 1):
            s += Fraction(i) * P[i] * E[k - i]
        E[k] = s / Fraction(k)
    return E

def auto_O_universal(m, a, k_total, all_Q):
    mults = [x for x in a if x % m == 0]
    j = len(mults)
    if j < 2 or j not in all_Q:
        return []
    non_mults = [x for x in a if x % m != 0]
    max_layer = j - 1
    Phi_m = get_cyclotomic_poly(m)
    
    def p_add(A, B):
        res = [Fraction(0)] * max(len(A), len(B))
        for i in range(len(A)):
            res[i] += A[i]
        for i in range(len(B)):
            res[i] += B[i]
        return res
    def p_scale(A, c): return [x * Fraction(c) for x in A]
    def p_mul_mod(A, B):
        res = [Fraction(0)] * (len(A) + len(B) - 1)
        for i in range(len(A)):
            for idx in range(len(B)):
                res[i+idx] += A[i] * B[idx]
        _, R = poly_div(res, Phi_m)
        return R

    S = [[Fraction(0)] for _ in range(max_layer)]
    S[0] = [Fraction(1)]
    A_poly = {0: [1]}
    for k in range(1, max_layer):
        prev = A_poly[k-1]
        nxt = [0] * (len(prev) + 1)
        for i, c in enumerate(prev):
            if c == 0:
                continue
            nxt[i] += c * i
            nxt[i+1] += c * (len(prev) - i)
        A_poly[k] = nxt
        
    for u in non_mults:
        v0 = get_inverse_poly(u, Phi_m)
        rho = [Fraction(0)] * (u + 1)
        rho[u] = Fraction(1)
        _, rho = poly_div(rho, Phi_m)
        v_list = []
        v_pow = v0
        for layer in range(max_layer):
            if layer == 0:
                v_list.append(v0)
                continue
            term = [Fraction(0)]
            curr_rho_p = [Fraction(1)]
            for power in range(len(A_poly[layer])):
                coeff = A_poly[layer][power]
                if coeff != 0:
                    term = p_add(term, p_scale(curr_rho_p, coeff))
                if power < len(A_poly[layer]) - 1:
                    curr_rho_p = p_mul_mod(curr_rho_p, rho)
            v_pow = p_mul_mod(v_pow, v0)
            vk = p_mul_mod(term, v_pow)
            scalar = ((-u)**layer) / Fraction(math.factorial(layer))
            v_list.append(p_scale(vk, scalar))
        new_S = [[Fraction(0)] for _ in range(max_layer)]
        for total_layer in range(max_layer):
            for l1 in range(total_layer + 1):
                l2 = total_layer - l1
                new_S[total_layer] = p_add(new_S[total_layer], p_mul_mod(S[l1], v_list[l2]))
        S = new_S
        
    C = get_shift_constants(non_mults, max_layer - 1)
    G = [[Fraction(0)] for _ in range(max_layer)]
    for layer in range(max_layer):
        for i in range(layer + 1):
            G[layer] = p_add(G[layer], p_scale(S[i], C[layer - i]))
            
    prod_m = reduce(lambda x, y: x * y, mults, 1)
    results = []
    layer_names = ["leading", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth"]
    
    for layer in range(max_layer):
        G_poly = G[layer]
        if all(v == 0 for v in G_poly):
            continue
        id_m_frac = [Fraction(0)] * m
        for n in range(m):
            s = Fraction(0)
            for i in range(len(G_poly)):
                s += G_poly[i] * Fraction(ramanujan_sum(m, n - i))
            id_m_frac[n] = s / Fraction(prod_m)
        denoms = [val.denominator for val in id_m_frac]
        lcm_den = lcm_list(denoms) if denoms else 1
        id_m = [int(val * lcm_den) for val in id_m_frac]
        if all(v == 0 for v in id_m):
            continue
        
        Q_idx = j - layer
        def make_pattern(id_arr, q_id, den, mod_val):
            return lambda n: Fraction(id_arr[n % mod_val], den) * eval_Q(all_Q[q_id], n)
            
        pat = make_pattern(id_m, Q_idx, lcm_den, m)
        expr = f"{id_m}[n%{m}] * Q_{Q_idx}(n) / {lcm_den}"
        lname = layer_names[layer] if layer < len(layer_names) else f"layer_{layer+1}"
        
        print(f"  [AUTO O{m} {lname}] j={j} pattern = {expr}")
        results.append((pat, expr, lcm_den, m))
    return results

def apply_auto_patterns(a, k, all_Q):
    results = []
    max_coin = max(a) if a else 2
    for m in range(2, max_coin + 1):
        mults = [x for x in a if x % m == 0]
        if len(mults) >= 2:
            results.extend(auto_O_universal(m, a, k, all_Q))
    return results

# ============================================================
#  AUTO CONSTANT (degree-0) PATTERN EXTRACTION
# ============================================================

def is_prime(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True

def get_column_vectors(errors, mod):
    cols = [[] for _ in range(mod)]
    for i, e in enumerate(errors):
        cols[i % mod].append(e)
    return cols

def extract_constant_pattern_from_errors(errors, mod, current_denom):
    if mod < 1 or len(errors) < mod:
        return None
    cols = get_column_vectors(errors, mod)
    reps = []
    for col in cols:
        if not col:
            return None
        reps.append(max(col))
    min_rep = min(reps)
    shifted = [r - min_rep for r in reps]
    if all(v == 0 for v in shifted):
        return None

    shifted_f = [Fraction(v) for v in shifted]
    cd = abs(int(current_denom)) if current_denom != 0 else 1
    nums = []
    ok_int = True
    for v in shifted_f:
        if v.denominator != 1:
            ok_int = False
            break
        nums.append(int(v))

    if ok_int:
        g = cd
        for v in nums:
            g = gcd(g, abs(v))
        if g == 0:
            return None
        ints = [v // g for v in nums]
        final_denom = cd // g
    else:
        pats = [v / Fraction(current_denom) for v in shifted_f]
        dens = [p.denominator for p in pats]
        final_denom = lcm_list(dens) if dens else 1
        ints = [int(p * final_denom) for p in pats]
        g = final_denom
        for v in ints:
            g = gcd(g, abs(v))
        if g > 1:
            ints = [v // g for v in ints]
            final_denom //= g

    if final_denom == 0 or all(v == 0 for v in ints):
        return None
        
    def make_const_pattern(coeffs, den, m_val):
        def pat(n):
            return Fraction(coeffs[n % m_val], den)
        return pat
    pat = make_const_pattern(ints, final_denom, mod)
    
    if mod == 1 or all(v == ints[0] for v in ints):
        c = ints[0]
        fr = Fraction(c, final_denom)
        c, final_denom = fr.numerator, fr.denominator
        expr = f"{c}/{final_denom}" if final_denom != 1 else f"{c}"
    else:
        expr = f"{ints}[n%{mod}] / {final_denom}" if final_denom != 1 else f"{ints}[n%{mod}]"
        
    return pat, expr, final_denom, mod, ints

def prioritize_moduli(coeffs, higher_order_mods=None):
    if higher_order_mods is None:
        higher_order_mods = set()
    primes, composites, others, deferred = [], [], [], []
    candidates = set()
    for c in coeffs:
        candidates.add(c)
        d = 2
        while d * d <= c:
            if c % d == 0:
                candidates.add(d)
                candidates.add(c // d)
            d += 1
    candidates = sorted(m for m in candidates if m >= 2)
    for m in candidates:
        multiplicity = sum(1 for c in coeffs if c % m == 0)
        if m in higher_order_mods:
            deferred.append(m)
            continue
        if is_prime(m) and multiplicity == 1:
            primes.append(m)
        elif multiplicity >= 1:
            composites.append((multiplicity, m))
        else:
            others.append(m)
    composites.sort()
    deferred = sorted(set(deferred))
    ordered = primes + [m for _, m in composites] + others + deferred
    seen = set()
    result = []
    for m in ordered:
        if m not in seen:
            seen.add(m)
            result.append(m)
    if 1 not in result:
        result.append(1)
    return result

def auto_constant_patterns(S, G_base, patterns, pattern_exprs, pattern_denoms,
                           coeffs, N, initial_denom, mode='A'):
    import re
    higher_order_mods = set()
    for expr in pattern_exprs:
        for mstr in re.findall(r'n%(\d+)', expr):
            higher_order_mods.add(int(mstr))
    already_mods = set()
    max_rounds = 20 if mode == 'F' else 15

    def is_floor_ok(errs_int, den):
        for e in errs_int:
            if e <= -den or e > 0:
                return False
        return True

    for round_idx in range(max_rounds):
        G = build_G(G_base, patterns)
        all_denoms = [initial_denom] + [d for d in pattern_denoms if d != 1]
        denom = lcm_list(all_denoms) if all_denoms else 1
        
        errors = [int(denom * (S[n] - G(n))) for n in range(N + 1)]
        err_max, err_min = max(errors), min(errors)
        err_range = err_max - err_min

        if mode == 'F':
            if err_range == 0:
                if err_max != 0:
                    a, b = Fraction(err_max, denom).numerator, Fraction(err_max, denom).denominator
                    def make_const(aa, bb):
                        def pat(n): return Fraction(aa, bb)
                        return pat
                    pat = make_const(a, b)
                    expr = f"{a}/{b}" if b != 1 else f"{a}"
                    print(f"\n[AUTO-CONST] [Mode F] Lỗi đã đạt trạng thái phẳng (min_err == max_err == {err_max}).")
                    print(f"         Thêm hằng số duy nhất: pattern = {expr}")
                    patterns.append(pat)
                    pattern_exprs.append(expr)
                    pattern_denoms.append(b)
                print("\n[AUTO-CONST] [Mode F] Đã bóc toàn bộ sóng bậc 0 thành công (hàm chính xác tuyệt đối).")
                return True
        else:
            if is_floor_ok(errors, denom):
                print("\n[AUTO-CONST] Floor condition đã thỏa mãn sau khi thêm các pattern hằng.")
                return True

            if err_range < denom and err_max != 0:
                a, b = Fraction(err_max, denom).numerator, Fraction(err_max, denom).denominator
                if a != 0:
                    def make_const(aa, bb):
                        def pat(n): return Fraction(aa, bb)
                        return pat
                    pat = make_const(a, b)
                    expr = f"{a}/{b}" if b != 1 else f"{a}"
                    print(f"\n[AUTO-CONST] range={err_range} < denom={denom} → chỉ cần hằng số:")
                    print(f"         pattern = {expr}")
                    patterns.append(pat)
                    pattern_exprs.append(expr)
                    pattern_denoms.append(b)
                    
                    p_val_int = (denom * a) // b
                    is_match = True
                    for err in errors:
                        new_err = err - p_val_int
                        if new_err <= -denom or new_err > 0:
                            is_match = False
                            break
                    
                    if is_match:
                        print("\n[AUTO-CONST] Floor condition đã thỏa mãn sau khi bù hằng số.")
                        return True
                    continue

        ordered_mods = prioritize_moduli(coeffs, higher_order_mods)
        if not ordered_mods:
            ordered_mods = list(range(1, max(coeffs) + 1))
        found_this_round = False
        
        for mod in ordered_mods:
            if mod in already_mods:
                continue
            result = extract_constant_pattern_from_errors(errors, mod, denom)
            if result is None:
                continue
            pat, expr, final_den, m_val, ints = result
            
            test_denoms = all_denoms + [final_den]
            test_denom = lcm_list(test_denoms)
            multiplier = test_denom // denom
            
            test_errors = [0] * (N + 1)
            for i in range(N + 1):
                pat_val_int = (test_denom * ints[i % m_val]) // final_den
                test_errors[i] = multiplier * errors[i] - pat_val_int

            old_abs_sum = sum(abs(e) for e in errors)
            new_abs_sum = sum(abs(e) for e in test_errors)
            old_max = max(errors) if errors else 0
            new_max = max(test_errors) if test_errors else 0

            if new_abs_sum >= old_abs_sum and new_max >= old_max:
                continue

            print(f"\n[AUTO-CONST] Tìm thấy pattern hằng modulo {mod}:")
            print(f"         coeffs = {ints}\n         pattern = {expr}")
            patterns.append(pat)
            pattern_exprs.append(expr)
            pattern_denoms.append(final_den)
            already_mods.add(mod)
            found_this_round = True
            break
            
        if not found_this_round:
            print("\n[AUTO-CONST] Không tìm thêm được pattern hằng số nào nữa.")
            break

    if mode == 'F':
        return max(errors) == min(errors)
    return is_floor_ok(errors, denom)


# ---------- manual pattern input ----------
def input_constant_pattern():
    print("\nDefine CONSTANT pattern(n).")
    print("Nhập modulo m (chu kỳ), tiếp theo là danh sách hệ số tương ứng m giá trị.")
    print("Cuối cùng là mẫu số (denominator).")
    print("Ví dụ tuần hoàn: m=3, coeffs=2 -1 -1, denom=54 → pattern(n) = [2, -1, -1][n%3] / 54")
    print("Ví dụ hằng số:   m=1, coeffs=6,       denom=7  → pattern(n) = 6/7")
    print("Gõ m=0 để hủy nhập.\n")

    m = int(input("modulo m > "))
    if m == 0:
        return None, None, None, 0

    coeffs_str = input(f"coefficients (cách nhau bởi khoảng trắng, độ dài {m}) > ")
    coeffs_pat = list(map(int, coeffs_str.split()))
    if len(coeffs_pat) != m:
        raise ValueError("Số lượng hệ số không khớp với modulo m")

    denom = int(input("denominator (scale) > "))
    
    if m == 1 or all(x == coeffs_pat[0] for x in coeffs_pat):
        c = coeffs_pat[0]
        fr = Fraction(c, denom)
        c_num, d_den = fr.numerator, fr.denominator
        coeffs_pat = [c_num] * m
        denom = d_den
        pattern_expr = f"{c_num}/{denom}" if denom != 1 else f"{c_num}"
        def pattern(n, c_val=c_num, d_val=denom):
            return Fraction(c_val, d_val)
    else:
        g = denom
        for v in coeffs_pat:
            g = gcd(g, abs(v))
        if g > 1:
            coeffs_pat = [v // g for v in coeffs_pat]
            denom //= g
        pattern_expr = f"{coeffs_pat}[n%{m}] / {denom}" if denom != 1 else f"{coeffs_pat}[n%{m}]"
        def pattern(n, coeffs=list(coeffs_pat), d_val=denom, mod_val=m):
            return Fraction(coeffs[n % mod_val], d_val)
        
    print(f"\n[Updated Pattern]: Defined m={m}, coeffs={coeffs_pat}, denom={denom}")
    print(f"[Pattern Expression]: {pattern_expr}")
    return pattern, pattern_expr, denom, m

# ---------- build G / error helpers ----------
def build_G(G_base, patterns):
    def G(n): return G_base(n) + sum(p(n) for p in patterns)
    return G

def error_table(S, G, N):
    return [S[n] - G(n) for n in range(N + 1)]

def extrema_by_mod(errors, mod):
    cols = [[] for _ in range(mod)]
    for i, e in enumerate(errors):
        cols[i % mod].append(e)
    return [(min(c), max(c)) for c in cols if c]

def check_floor_condition(S, G, N):
    for n in range(N + 1):
        g = G(n)
        floor_g = Fraction(g.numerator // g.denominator, 1)
        if S[n] != floor_g:
            return False
    return True

def print_final_solution(base_expr, pattern_exprs, coeffs, mode='A'):
    valid_exprs = [e for e in pattern_exprs if e != "0"]
    g_terms = "".join(f" - {e[1:].lstrip()}" if e.startswith("-") else f" + {e}" for e in valid_exprs)
    print(f"\n[FINAL G(n) EXPRESSION]\nG(n) = {base_expr}{g_terms}")
    
    if mode == 'F':
        print("\n||" + ",".join(map(str, coeffs)) + "; n|| == G(n) (Hàm chính xác tuyệt đối)")
    else:
        print("\n||" + ",".join(map(str, coeffs)) + "; n|| == floor(G(n))")
    print("\nDone.\n")


# ===============================
# MAIN WORKFLOW
# ===============================
def run():
    coeffs = list(map(int, input("coins (space separated) > ").split()))
    t0_dp = time.perf_counter()
    k = len(coeffs)
    if k < 2:
        print("k must be >=2 for denumerant")
        return
    P = reduce(lambda x, y: x * y, coeffs)
    g = reduce(gcd, coeffs)
    if g > 1:
        print("\nWarning: GCD > 1, S_n = 0 if n not divisible by GCD.")

    N = lcm_list(coeffs)
    print(f"\n[1] Computing S_n by DP strictly up to N = {N} ...")
    S = compute_S_dp(coeffs, N)
    t1_dp = time.perf_counter()
    print(f"\n  [Timer] hoàn tất trong: {t1_dp - t0_dp:.4f} giây")
    
    print("\n[2] Computing Bernoulli numbers and Q_poly ...")
    t0_auto = time.perf_counter()
    B = compute_bernoulli(max(k, 10))

    all_Q = {}
    for j in range(2, k + 1):
        all_Q[j] = get_Q_poly(j, coeffs, B)
    Q_coeffs = all_Q[k]
    print("\n" + "-" * 60)
    print("CÁC ĐA THỨC Q_j(n) (2 ≤ j ≤ k)")
    print("-" * 60)
    for j in range(2, k + 1):
        print(f"Q_{j}(n) = {poly_to_string(all_Q[j])}")
    print("-" * 60)

    base_expr = f"Q_{k}(n) / {P}"
    P_frac = Fraction(P, 1)
    denoms = [(Q_coeffs[d] / P_frac).denominator for d in range(k) if Q_coeffs[d] != 0]
    initial_denom = lcm_list(denoms) if denoms else 1
    G_base = get_G_base_function(k, Q_coeffs, P)
    print(f"\n[Base Polynomial]:\nG_base(n) = {base_expr}")

    patterns = []
    pattern_exprs = []
    pattern_denoms = []

    print("\n[3] Tự động nạp Universal Auto Patterns ...")
    auto_list = apply_auto_patterns(coeffs, k, all_Q)
    for pat, expr, den, m_auto in auto_list:
        patterns.append(pat)
        pattern_exprs.append(expr)
        pattern_denoms.append(den)

    base_patterns = list(patterns)
    base_exprs = list(pattern_exprs)
    base_denoms = list(pattern_denoms)
    t1_auto = time.perf_counter()
    print(f"\n   [Timer] hoàn tất trong: {t1_auto - t0_auto:.4f} giây")
    
    # INTERACTIVE MENU WORKFLOW
        # INTERACTIVE MENU WORKFLOW
    while True:
        all_denoms = [initial_denom] + [d for d in pattern_denoms if d != 1]
        denom = lcm_list(all_denoms) if all_denoms else 1
        
        print(f"\n[Denom] = {denom}")
        print("  Auto const        : A")
        print("  Force Flat (No fl): F")
        print("  Check modulo      : C")
        print("  Add manual pattern: M")
        print("  Reset             : R")
        print("  Quit              : Q")
        
        choice = input("\nChoice > ").strip().upper()
        
        if choice in ['A', 'F']:
            t0_const = time.perf_counter()
            success = auto_constant_patterns(
                S, G_base, patterns, pattern_exprs, pattern_denoms,
                coeffs, N, initial_denom, mode=choice
            )
            t1_const = time.perf_counter()
            print(f"  [Timer] hoàn tất trong: {t1_const - t0_const:.4f} giây")
            if success:
                print_final_solution(base_expr, pattern_exprs, coeffs, mode=choice)
                break

        elif choice == 'C':
            G = build_G(G_base, patterns)
            errors = [int(denom * (S[n] - G(n))) for n in range(N + 1)]
            while True:
                m_str = input("\nCheck bảng sai số theo modulo (Enter để quay lại Menu) > ").strip()
                if not m_str:
                    break
                m_val = int(m_str)
                if m_val <= 0:
                    continue
                ex = extrema_by_mod(errors, m_val)
                for i, (mn, mx) in enumerate(ex):
                    print(f"mod {m_val}, class {i}: min={mn}, max={mx}")

        elif choice == 'M':
            pat_info = input_constant_pattern()
            if pat_info[0] is not None:
                pattern, pattern_expr, pattern_denom, m = pat_info
                patterns.append(pattern)
                pattern_exprs.append(pattern_expr)
                pattern_denoms.append(pattern_denom)

                G = build_G(G_base, patterns)
                if check_floor_condition(S, G, N):
                    print_final_solution(base_expr, pattern_exprs, coeffs, mode='A')
                    break

        elif choice == 'R':
            patterns = list(base_patterns)
            pattern_exprs = list(base_exprs)
            pattern_denoms = list(base_denoms)
            print("\n>> Đã reset về trạng thái chỉ bao gồm Auto Patterns.")

        elif choice == 'Q':
            print("\nDone.")
            break

if __name__ == "__main__":
    run()
