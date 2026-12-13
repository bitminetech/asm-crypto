import Proofs.KzgShiftVals.RISCVBranches

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult Footprints restore_saved)
open Crypto.P256.ModAdd (Words)

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) :
    addr &&& ~~~(1 : Addr) = addr := by
  have low : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) :=
      by rw [low]; exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [show (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

theorem Site.destination_pc (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.start) : (site.called s).pc = multiplyBase base := by
  rw [site.prepare, site.call_effect (site.prepare_pc pc)]

theorem registers_at_pc (s : CPU) (pc : Addr) (r : Reg) : ({s with pc := pc} : CPU).reg r = s.reg r := rfl

theorem Site.link_register (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    (site.called s).reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4) := by
  rw [site.prepare, site.call_effect (site.prepare_pc pc), registers_at_pc, reg_put]
  rfl

theorem Site.return_pc (site : Site) {base : Addr} {s t : CPU} {answer : Words}
    (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (align : base.toNat % 2 = 0) (effect : SerialResult (site.called s) t answer) :
    t.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
  rw [effect.pc, show (site.called s).reg 1 = _ from site.link_register pc]
  apply aligned_return
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, align]
  cases site <;> rfl

theorem child_keeps_loop {s t : CPU} {answer : Words} (footprint : Footprints s)
    (effect : SerialResult s t answer) (r : Reg)
    (member : r = 2#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5) :
    t.reg r = s.reg r := by
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact effect.stack
  · exact restore_saved s t answer footprint effect (9, 1) (by decide +kernel) (by decide)
  · exact restore_saved s t answer footprint effect (18, 2) (by decide +kernel) (by decide)
  · exact restore_saved s t answer footprint effect (19, 3) (by decide +kernel) (by decide)
  · exact restore_saved s t answer footprint effect (20, 4) (by decide +kernel) (by decide)

end Crypto.Kzg.ShiftVals.RISCV64
