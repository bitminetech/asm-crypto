import Proofs.BlsFinalExponentiation.X86Dispatch
import Proofs.BlsFinalExponentiation.X86Path

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable [FeatureProfile]

def childBudget : Op → Nat
  | .inverse => BlsFp12Inverse.X86_64.instructionBound
  | .conjugate => 483
  | .multiply _ => BlsFp12MulStandard.X86_64.instructionBound
  | .frobenius => BlsFp12Frobenius.X86_64.traceCount
  | .power _ => BlsFp12CyclotomicPow.X86_64.traceBound

def machine (start : Cpu) (a : Authority) : Machine Cpu Event where
  memory s := byteView s.mem
  run := Path start a
  append := fun first last => first.append last
  cost st := (arguments st.site).length + 1 + childBudget st.site.op

structure Returned (l : Layout) (site : Site) (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  status : t.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  effect : Effect l site (byteView s.mem) (byteView t.mem)

def Paired (x y : Cpu) (a b : Authority) (l : Layout) (site : Site) (s t : Cpu) : Prop :=
  ∃ u v events, events.length ≤ childBudget site.op ∧
    Path x a s events u ∧ Path y b t events v ∧
    Returned l site s u ∧ Returned l site t v

structure AtCall (start : Cpu) (l : Layout) (st : Stage) (s : Cpu) : Prop extends Located start.rip l st s where
  depth : l.child = ⟨s.regs.get .rsp - 3560#64, 3568⟩
  valid : l.child.Valid
  link : s.mem.readSize .q (s.regs.get .rsp) = start.rip + BitVec.ofNat 64 st.next

theorem AtCall.inside {start : Cpu} {l : Layout} {st : Stage} {s : Cpu}
    (h : AtCall start l st s) (n : Nat) (bound : n ≤ 3560) (p : Val)
    (hit : (stackRegion (s.regs.get .rsp) n).Contains p) : l.child.Contains p := by
  apply regionSlice_inside _ (3560 - n) n h.valid
  · rw [h.depth]
    change 3560 - n + n ≤ 3568
    omega
  · rw [h.depth]
    have eq : s.regs.get .rsp - 3560#64 + BitVec.ofNat 64 (3560 - n) = s.regs.get .rsp - BitVec.ofNat 64 n := by
      rw [show (3560#64) = BitVec.ofNat 64 (3560 - n) + BitVec.ofNat 64 n by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel bound]]
      bv_omega
    unfold Crypto.HMACSHA256.regionSlice
    simp only [eq]
    exact hit

omit [FeatureProfile] in
theorem Returned.pointers {l : Layout} {site : Site} {s t : Cpu} (r : Returned l site s t)
    (h : Pointers l s) : Pointers l t :=
  ⟨(r.saved 0).trans h.dst, (r.saved 1).trans h.src, (r.saved 2).trans h.work, (r.saved 3).trans h.table⟩

end Crypto.BlsFinalExponentiation.X86_64
