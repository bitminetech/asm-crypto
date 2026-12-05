import Proofs.BlsFpPow.X86LeadingScan
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants leaWord)

def digitScale : Instr := ⟨.imulr .q .rax (.reg .rax) (some 48#64), 4⟩
def digitOffset : Ea := { base := some .rsp, index := some .rax, scale := .s1, disp := 48#64 }
def digitPointer (dest : GPR) : Instr := ⟨.lea .q dest digitOffset, 5⟩

def leadingPointers : List Instr :=
  [digitScale, digitPointer .r13, leaWord .rcx .r13 0#64 4, leaWord .rdx .rsp 0#64 4]

def multiplyPointers : List Instr :=
  [digitScale, digitPointer .rdx, leaWord .rdi .rsp 0#64 4, leaWord .rsi .rsp 0#64 4]

set_option maxRecDepth 17000 in
theorem digit_pointer_sites :
    checkedFragment 319 leadingPointers = true ∧ checkedFragment 521 multiplyPointers = true := by
  decide +kernel

private theorem scale_digit (s : Cpu) (live : s.ms = none) :
    step digitScale s = {s with
      regs := s.regs.set .rax (s.regs.get .rax * 48#64)
      flags := (step digitScale s).flags
      oracle := (step digitScale s).oracle
      rip := s.rip + 4#64} := by
  simp (config := {decide := true}) [digitScale, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q,
    imulrEncodable, Crypto.Kzg.FrMul.X86_64.imul_low]

private theorem digit_pointer (s : Cpu) (dest : GPR) (live : s.ms = none) :
    step (digitPointer dest) s = {s with
      regs := s.regs.set dest (s.regs.get .rsp + s.regs.get .rax + 48#64)
      rip := s.rip + 5#64} := by
  rw [digitPointer, step_lea _ _ _ live rfl]
  simp [Value.writeView_q, digitOffset, Ea.offset, Scale.toVal, BitVec.add_assoc]

theorem digit_pointer_grants (a : Authority) (s : Cpu) :
    DataGrants a leadingPointers s ∧ DataGrants a multiplyPointers s := by
  constructor <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem scaled_displacement (sp : Val) (i : Nat) :
    sp + BitVec.ofNat 64 i * 48#64 + 48#64 = tableAddressAt sp i := by
  unfold tableAddressAt
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm i 48, Nat.add_comm (48 * i)]

structure LeadingPointers (s t : Cpu) (src : Val) : Prop where
  source : t.regs.get .rcx = src
  destination : t.regs.get .rdx = s.regs.get .rsp
  other : ∀ r, GPR.rax ≠ r → GPR.r13 ≠ r → GPR.rcx ≠ r → GPR.rdx ≠ r → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  active : t.ms = none
  pc : t.rip = s.rip + 17#64

set_option maxRecDepth 15000 in
theorem leading_pointers (s : Cpu) (i : Fin 16) (live : s.ms = none)
    (digit : s.regs.get .rax = BitVec.ofNat 64 i.val) :
    LeadingPointers s (execute leadingPointers s) (tableAddressAt (s.regs.get .rsp) i.val) := by
  let scaled := step digitScale s
  let point := step (digitPointer .r13) scaled
  let source := step (leaWord .rcx .r13 0#64 4) point
  have first := scale_digit s live
  have scaledLive : scaled.ms = none := (congrArg Cpu.ms first).trans live
  have second := digit_pointer scaled .r13 scaledLive
  have pointLive : point.ms = none := (congrArg Cpu.ms second).trans scaledLive
  have third := lea_word_effect point .rcx .r13 0#64 4 pointLive
  have sourceLive : source.ms = none := (congrArg Cpu.ms third).trans pointLive
  have fourth := lea_word_effect source .rdx .rsp 0#64 4 sourceLive
  change LeadingPointers s (step (leaWord .rdx .rsp 0#64 4) source) _
  rw [fourth, show source = _ from third, show point = _ from second, show scaled = _ from first]
  constructor
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, digit, scaled_displacement]
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · intro r ar tr cr dr
    rw [Regs.get_set_ne _ _ _ _ dr, Regs.get_set_ne _ _ _ _ cr, Regs.get_set_ne _ _ _ _ tr,
      Regs.get_set_ne _ _ _ _ ar]
  · rfl
  · exact live
  · change s.rip + 4#64 + 5#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl

structure MultiplyPointers (s t : Cpu) (rhs : Val) : Prop where
  output : t.regs.get .rdi = s.regs.get .rsp
  left : t.regs.get .rsi = s.regs.get .rsp
  right : t.regs.get .rdx = rhs
  other : ∀ r, GPR.rax ≠ r → GPR.rdx ≠ r → GPR.rdi ≠ r → GPR.rsi ≠ r → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  active : t.ms = none
  pc : t.rip = s.rip + 17#64

set_option maxRecDepth 15000 in
theorem multiply_pointers (s : Cpu) (i : Fin 16) (live : s.ms = none)
    (digit : s.regs.get .rax = BitVec.ofNat 64 i.val) :
    MultiplyPointers s (execute multiplyPointers s) (tableAddressAt (s.regs.get .rsp) i.val) := by
  let scaled := step digitScale s
  let point := step (digitPointer .rdx) scaled
  let dest := step (leaWord .rdi .rsp 0#64 4) point
  have first := scale_digit s live
  have scaledLive : scaled.ms = none := (congrArg Cpu.ms first).trans live
  have second := digit_pointer scaled .rdx scaledLive
  have pointLive : point.ms = none := (congrArg Cpu.ms second).trans scaledLive
  have third := lea_word_effect point .rdi .rsp 0#64 4 pointLive
  have destLive : dest.ms = none := (congrArg Cpu.ms third).trans pointLive
  have fourth := lea_word_effect dest .rsi .rsp 0#64 4 destLive
  change MultiplyPointers s (step (leaWord .rsi .rsp 0#64 4) dest) _
  rw [fourth, show dest = _ from third, show point = _ from second, show scaled = _ from first]
  constructor
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, digit, scaled_displacement]
  · intro r ar dr di si
    rw [Regs.get_set_ne _ _ _ _ si, Regs.get_set_ne _ _ _ _ di, Regs.get_set_ne _ _ _ _ dr,
      Regs.get_set_ne _ _ _ _ ar]
  · rfl
  · exact live
  · change s.rip + 4#64 + 5#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsFpPow.X86_64
