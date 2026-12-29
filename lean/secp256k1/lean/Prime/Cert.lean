import Prime.Pock

namespace Prime

theorem c0 : IsPrime 3 :=
  pock_check 3 2 [(2, 1)]
    (allP_cons prime_two (allP_nil))
    (by decide +kernel)

theorem c1 : IsPrime 5 :=
  pock_check 5 2 [(2, 2)]
    (allP_cons prime_two (allP_nil))
    (by decide +kernel)

theorem c2 : IsPrime 7 :=
  pock_check 7 3 [(2, 1), (3, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_nil)))
    (by decide +kernel)

theorem c3 : IsPrime 11 :=
  pock_check 11 2 [(2, 1), (5, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_nil)))
    (by decide +kernel)

theorem c4 : IsPrime 13 :=
  pock_check 13 2 [(2, 2), (3, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_nil)))
    (by decide +kernel)

theorem c5 : IsPrime 17 :=
  pock_check 17 3 [(2, 4)]
    (allP_cons prime_two (allP_nil))
    (by decide +kernel)

theorem c6 : IsPrime 19 :=
  pock_check 19 2 [(2, 1), (3, 2)]
    (allP_cons prime_two (allP_cons c0 (allP_nil)))
    (by decide +kernel)

theorem c7 : IsPrime 23 :=
  pock_check 23 5 [(2, 1), (11, 1)]
    (allP_cons prime_two (allP_cons c3 (allP_nil)))
    (by decide +kernel)

theorem c8 : IsPrime 29 :=
  pock_check 29 2 [(2, 2), (7, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_nil)))
    (by decide +kernel)

theorem c9 : IsPrime 31 :=
  pock_check 31 3 [(2, 1), (3, 1), (5, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_nil))))
    (by decide +kernel)

theorem c10 : IsPrime 37 :=
  pock_check 37 2 [(2, 2), (3, 2)]
    (allP_cons prime_two (allP_cons c0 (allP_nil)))
    (by decide +kernel)

theorem c11 : IsPrime 41 :=
  pock_check 41 6 [(2, 3), (5, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_nil)))
    (by decide +kernel)

theorem c12 : IsPrime 59 :=
  pock_check 59 2 [(2, 1), (29, 1)]
    (allP_cons prime_two (allP_cons c8 (allP_nil)))
    (by decide +kernel)

theorem c13 : IsPrime 67 :=
  pock_check 67 2 [(2, 1), (3, 1), (11, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c3 (allP_nil))))
    (by decide +kernel)

theorem c14 : IsPrime 83 :=
  pock_check 83 2 [(2, 1), (41, 1)]
    (allP_cons prime_two (allP_cons c11 (allP_nil)))
    (by decide +kernel)

theorem c15 : IsPrime 101 :=
  pock_check 101 2 [(2, 2), (5, 2)]
    (allP_cons prime_two (allP_cons c1 (allP_nil)))
    (by decide +kernel)

theorem c16 : IsPrime 103 :=
  pock_check 103 5 [(2, 1), (3, 1), (17, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c5 (allP_nil))))
    (by decide +kernel)

theorem c17 : IsPrime 113 :=
  pock_check 113 3 [(2, 4), (7, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_nil)))
    (by decide +kernel)

theorem c18 : IsPrime 131 :=
  pock_check 131 2 [(2, 1), (5, 1), (13, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_cons c4 (allP_nil))))
    (by decide +kernel)

theorem c19 : IsPrime 149 :=
  pock_check 149 2 [(2, 2), (37, 1)]
    (allP_cons prime_two (allP_cons c10 (allP_nil)))
    (by decide +kernel)

theorem c20 : IsPrime 239 :=
  pock_check 239 7 [(2, 1), (7, 1), (17, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_cons c5 (allP_nil))))
    (by decide +kernel)

theorem c21 : IsPrime 271 :=
  pock_check 271 6 [(2, 1), (3, 3), (5, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_nil))))
    (by decide +kernel)

theorem c22 : IsPrime 443 :=
  pock_check 443 2 [(2, 1), (13, 1), (17, 1)]
    (allP_cons prime_two (allP_cons c4 (allP_cons c5 (allP_nil))))
    (by decide +kernel)

theorem c23 : IsPrime 631 :=
  pock_check 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_cons c2 (allP_nil)))))
    (by decide +kernel)

theorem c24 : IsPrime 887 :=
  pock_check 887 5 [(2, 1), (443, 1)]
    (allP_cons prime_two (allP_cons c22 (allP_nil)))
    (by decide +kernel)

theorem c25 : IsPrime 1627 :=
  pock_check 1627 3 [(2, 1), (3, 1), (271, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c21 (allP_nil))))
    (by decide +kernel)

theorem c26 : IsPrime 2621 :=
  pock_check 2621 2 [(2, 2), (5, 1), (131, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_cons c18 (allP_nil))))
    (by decide +kernel)

theorem c27 : IsPrime 2657 :=
  pock_check 2657 3 [(2, 5), (83, 1)]
    (allP_cons prime_two (allP_cons c14 (allP_nil)))
    (by decide +kernel)

theorem c28 : IsPrime 2861 :=
  pock_check 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_cons c3 (allP_cons c4 (allP_nil)))))
    (by decide +kernel)

theorem c29 : IsPrime 4051 :=
  pock_check 4051 10 [(2, 1), (3, 4), (5, 2)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_nil))))
    (by decide +kernel)

theorem c30 : IsPrime 4423 :=
  pock_check 4423 3 [(2, 1), (3, 1), (11, 1), (67, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c3 (allP_cons c13 (allP_nil)))))
    (by decide +kernel)

theorem c31 : IsPrime 5323 :=
  pock_check 5323 5 [(2, 1), (3, 1), (887, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c24 (allP_nil))))
    (by decide +kernel)

theorem c32 : IsPrime 7723 :=
  pock_check 7723 3 [(2, 1), (3, 3), (11, 1), (13, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c3 (allP_cons c4 (allP_nil)))))
    (by decide +kernel)

theorem c33 : IsPrime 13441 :=
  pock_check 13441 11 [(2, 7), (3, 1), (5, 1), (7, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_cons c2 (allP_nil)))))
    (by decide +kernel)

theorem c34 : IsPrime 16699 :=
  pock_check 16699 3 [(2, 1), (3, 1), (11, 2), (23, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c3 (allP_cons c7 (allP_nil)))))
    (by decide +kernel)

theorem c35 : IsPrime 24809 :=
  pock_check 24809 6 [(2, 3), (7, 1), (443, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_cons c22 (allP_nil))))
    (by decide +kernel)

theorem c36 : IsPrime 41201 :=
  pock_check 41201 3 [(2, 4), (5, 2), (103, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_cons c16 (allP_nil))))
    (by decide +kernel)

theorem c37 : IsPrime 85831 :=
  pock_check 85831 3 [(2, 1), (3, 1), (5, 1), (2861, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_cons c28 (allP_nil)))))
    (by decide +kernel)

theorem c38 : IsPrime 96557 :=
  pock_check 96557 2 [(2, 2), (101, 1), (239, 1)]
    (allP_cons prime_two (allP_cons c15 (allP_cons c20 (allP_nil))))
    (by decide +kernel)

theorem c39 : IsPrime 120233 :=
  pock_check 120233 3 [(2, 3), (7, 1), (19, 1), (113, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_cons c6 (allP_cons c17 (allP_nil)))))
    (by decide +kernel)

theorem c40 : IsPrime 107361793816595537 :=
  pock_check 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1)]
    (allP_cons prime_two (allP_cons c34 (allP_cons c37 (allP_nil))))
    (by decide +kernel)

theorem c41 : IsPrime 173378833005251801 :=
  pock_check 173378833005251801 6 [(2, 3), (5, 2), (2621, 1), (24809, 1)]
    (allP_cons prime_two (allP_cons c1 (allP_cons c26 (allP_cons c35 (allP_nil)))))
    (by decide +kernel)

theorem c42 : IsPrime 174723607534414371449 :=
  pock_check 174723607534414371449 3 [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1)]
    (allP_cons prime_two (allP_cons c5 (allP_cons c12 (allP_cons c29 (allP_cons c39 (allP_nil))))))
    (by decide +kernel)

theorem c43 : IsPrime 22149492674086928081353 :=
  pock_check 22149492674086928081353 5 [(2, 3), (3, 1), (5323, 1), (173378833005251801, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c31 (allP_cons c41 (allP_nil)))))
    (by decide +kernel)

theorem c44 : IsPrime 132896956044521568488119 :=
  pock_check 132896956044521568488119 6 [(2, 1), (3, 1), (22149492674086928081353, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c43 (allP_nil))))
    (by decide +kernel)

theorem c45 : IsPrime 255515944373312847190720520512484175977 :=
  pock_check 255515944373312847190720520512484175977 3 [(2, 3), (7, 2), (11, 1), (1627, 1), (2657, 1), (4423, 1), (41201, 1), (96557, 1)]
    (allP_cons prime_two (allP_cons c2 (allP_cons c3 (allP_cons c25 (allP_cons c27 (allP_cons c30 (allP_cons c36 (allP_cons c38 (allP_nil)))))))))
    (by decide +kernel)

theorem c46 : IsPrime 205115282021455665897114700593932402728804164701536103180137503955397371 :=
  pock_check 205115282021455665897114700593932402728804164701536103180137503955397371 10 [(2, 1), (3, 1), (5, 1), (29, 2), (31, 1), (7723, 1), (132896956044521568488119, 1), (255515944373312847190720520512484175977, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c1 (allP_cons c8 (allP_cons c9 (allP_cons c32 (allP_cons c44 (allP_cons c45 (allP_nil)))))))))
    (by decide +kernel)

theorem c47 : IsPrime 115792089237316195423570985008687907852837564279074904382605163141518161494337 :=
  pock_check 115792089237316195423570985008687907852837564279074904382605163141518161494337 7 [(2, 6), (3, 1), (149, 1), (631, 1), (107361793816595537, 1), (174723607534414371449, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c19 (allP_cons c23 (allP_cons c40 (allP_cons c42 (allP_nil)))))))
    (by decide +kernel)

theorem c48 : IsPrime 115792089237316195423570985008687907853269984665640564039457584007908834671663 :=
  pock_check 115792089237316195423570985008687907853269984665640564039457584007908834671663 3 [(2, 1), (3, 1), (7, 1), (13441, 1), (205115282021455665897114700593932402728804164701536103180137503955397371, 1)]
    (allP_cons prime_two (allP_cons c0 (allP_cons c2 (allP_cons c33 (allP_cons c46 (allP_nil))))))
    (by decide +kernel)

theorem prime_p : IsPrime 115792089237316195423570985008687907853269984665640564039457584007908834671663 := c48

theorem prime_n : IsPrime 115792089237316195423570985008687907852837564279074904382605163141518161494337 := c47

end Prime
