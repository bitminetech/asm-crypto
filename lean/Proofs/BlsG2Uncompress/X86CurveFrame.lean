import Proofs.BlsG2Uncompress.X86CallCursor

set_option maxRecDepth 25000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

def coord (a t : Cpu) (idx : Nat) : Element :=
  (readFp2 (byteView t.mem) (a.regs.get .rsp + BitVec.ofNat 64 idx)).bytes

theorem coord_zero (a t : Cpu) :
    coord a t 0 = (readFp2 (byteView t.mem) (a.regs.get .rsp)).bytes := by
  simp only [coord, BitVec.add_zero]

theorem AtChild.coord_eq (h : AtChild fast base site a s t) (idx : Nat) (fits : idx + 96 ≤ 408) :
    coord a t idx = coord a s idx := by rw [coord, coord, h.read idx fits]

theorem Invoke.after {ι : Type} {family : Family ι} {trace : List Event}
    (h : Invoke fast base site ra a s ev t) (code : CodeAuthority (instructions fast) base ra)
    (path : LinkedReplay family ra t trace u) (frame : CallFrame t u) :
    Reached fast base (site.offset + 5) ra a u :=
  ⟨h.child.returned frame, h.kept.trans (preserved path),
    path.keeps_code ⟨code.code, code.separate⟩ h.image⟩

structure WritesField (a s t : Cpu) (depth dst : Nat) : Prop where
  frame : ∀ p, ¬(Region.mk (a.regs.get .rsp - BitVec.ofNat 64 (depth + 8)) depth).Contains p →
    ¬(Region.mk (a.regs.get .rsp + BitVec.ofNat 64 dst) 96).Contains p → t.mem.read p = s.mem.read p

variable {depth dst : Nat}

theorem WritesField.words (h : WritesField a s t depth dst) (room : WorkBounds a)
    (lower : depth + 8 ≤ (a.regs.get .rsp).toNat) (upper : dst + 96 ≤ 408)
    (idx : Nat) (fits : idx + 48 ≤ 408) (away : idx + 48 ≤ dst ∨ dst + 96 ≤ idx) :
    readWords (byteView t.mem) (a.regs.get .rsp + BitVec.ofNat 64 idx) =
    readWords (byteView s.mem) (a.regs.get .rsp + BitVec.ofNat 64 idx) := by
  have add := room.add idx (by omega)
  have out := room.add dst (by omega)
  have eq : (BitVec.ofNat 64 (depth + 8)).toNat = depth + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := room.upper; omega)]
  have sub : (a.regs.get .rsp - BitVec.ofNat 64 (depth + 8)).toNat =
      (a.regs.get .rsp).toNat - (depth + 8) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, eq]; exact lower), eq]
  apply Crypto.BlsFp12Conjugate.words_agree _ _
  · change (a.regs.get .rsp + BitVec.ofNat 64 idx).toNat + 48 ≤ 2^64
    have := room.upper
    omega
  · intro p inside
    simp only [Region.Contains] at inside
    simp only [byteView, Arm64.Memory.ofFn]
    rw [h.frame p (by simp only [Region.Contains, sub]; omega) (by simp only [Region.Contains, out]; omega)]

theorem WritesField.coord_eq (h : WritesField a s t depth dst) (room : WorkBounds a)
    (lower : depth + 8 ≤ (a.regs.get .rsp).toNat) (upper : dst + 96 ≤ 408)
    (idx : Nat) (fits : idx + 96 ≤ 408) (away : idx + 96 ≤ dst ∨ dst + 96 ≤ idx) :
    coord a t idx = coord a s idx := by
  unfold coord readFp2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.words room lower upper idx (by omega) (by omega),
    h.words room lower upper (idx + 48) (by omega) (by omega)]

theorem SquareCall.writes (call : SquareCall fast (CallSite.square.target fast base) ra t ev u)
    (h : AtChild fast base .square a s t) : WritesField a t u 312 192 := by
  constructor
  intro p stk out
  apply call.outside
  change ¬((Region.mk (t.regs.get .rsi) 96).Contains p ∨
    (Region.mk (t.regs.get .rsp - 312#64) 312).Contains p)
  simp only [h.step.stack, h.step.second, CallSite.second, h.before.stack, BitVec.sub_sub]
  exact fun hit => hit.elim out stk

theorem MulCall.writes (call : MulCall fast (CallSite.cube.target fast base) ra t ev u)
    (h : AtChild fast base .cube a s t) : WritesField a t u 312 288 := by
  constructor
  intro p stk out
  apply call.outside
  change ¬((Region.mk (t.regs.get .rdx) 96).Contains p ∨
    (Region.mk (t.regs.get .rsp - 312#64) 312).Contains p)
  simp only [h.step.stack, h.step.third, CallSite.third, h.before.stack, BitVec.sub_sub]
  exact fun hit => hit.elim out stk

#print axioms coord_zero
#print axioms AtChild.coord_eq
#print axioms Invoke.after
#print axioms WritesField.words
#print axioms WritesField.coord_eq
#print axioms SquareCall.writes
#print axioms MulCall.writes

end Crypto.BlsG2Uncompress.X86_64
