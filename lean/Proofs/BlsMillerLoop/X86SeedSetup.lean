import Proofs.BlsMillerLoop.X86SeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

def seedDest (acc : Bool) (s : X86.Cpu) : Word := if acc then s.regs.get .rbx else s.regs.get .r15 + 480#64
def oneSite (acc : Bool) : Nat := if acc then 508 else 379
def poolAddr (base : Word) : Word := base + BitVec.ofInt 64 x86OneDelta
def clearCount (acc : Bool) : Nat := if acc then 66 else 6
def limbWidth (acc : Bool) : Word := if acc then 10#64 else 14#64
def clearWidth (acc : Bool) : Word := if acc then 6#64 else 9#64

theorem relative_one (s : Cpu) (disp : Word) (live : s.ms = none) :
    X86.step ⟨.lea .q .rcx {ripRel := true,disp := disp},7⟩ s =
      {s with regs := s.regs.set .rcx (s.rip + 7#64 + disp),rip := s.rip + 7#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset,Value.writeView_q]

def xySetup : List Instr :=
  [⟨.lea .q .rcx (fromReg .r15 0),3⟩,⟨.lea .q .rdx (fromReg .r15 288),7⟩]
def limbSetup (acc : Bool) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta-(oneSite acc : Int)-7)},7⟩,
   if acc then ⟨.lea .q .rdx (fromReg .rbx 0),3⟩ else ⟨.lea .q .rdx (fromReg .r15 480),7⟩]
def clearSetup (acc : Bool) : List Instr :=
  [if acc then ⟨.lea .q .rcx (fromReg .rbx 48),4⟩ else ⟨.lea .q .rcx (fromReg .r15 528),7⟩,clear]

theorem SeedBlock.thenBlock {s t u : X86.Cpu} {i j : Word} {m n : Arm64.Memory}
    (h : SeedBlock s t i m) (g : SeedBlock t u j n) : SeedBlock s u (i+j) n :=
  ⟨h.kept.trans g.kept,g.stack.trans h.stack,by rw [g.pc,h.pc,BitVec.add_assoc],
    g.live,g.mem⟩

theorem Carried.dest {s t : X86.Cpu} (h : Carried s t) (acc : Bool) :
    seedDest acc t = seedDest acc s := by
  cases acc
  · exact congrArg (· + 480#64) h.r15
  · exact h.rbx

theorem prepare_xy (s : X86.Cpu) (live : s.ms = none) :
    let t := execute (xySetup) s
    SeedBlock s t 10#64 (memory s) ∧ src t = s.regs.get .r15 ∧ dst t = s.regs.get .r15 + 288#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [xySetup,memory,
      src,dst,execute,live,Crypto.BlsFp2Neg.X86_64.lea_reg,Regs.get_set_ne,BitVec.add_assoc]

theorem prepare_limb (s : X86.Cpu) (live : s.ms = none) (acc : Bool) (base : Word) (pc : s.rip = base + BitVec.ofNat 64 (oneSite acc)) :
    let t := execute (limbSetup acc) s
    SeedBlock s t (limbWidth acc) (memory s) ∧ src t = poolAddr base ∧ dst t = seedDest acc s := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,seedDest,limbWidth,
      src,dst,execute,live,Crypto.BlsFp2Neg.X86_64.lea_reg,Regs.get_set_ne,relative_one,pc,poolAddr,oneSite,BitVec.add_assoc]

theorem prepare_clear (s : X86.Cpu) (live : s.ms = none) (acc : Bool) :
    let t := execute (clearSetup acc) s
    SeedBlock s t (clearWidth acc) (memory s) ∧ t.regs.get .rcx = seedDest acc s + 48#64 ∧ t.regs.get .rax = 0#64 := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,seedDest,clearWidth,
      execute,clear,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Crypto.HMACSHA256.X86_64.xor_accumulator,Cpu.undefBit,Regs.get_set_ne,BitVec.add_assoc]

#print axioms relative_one
#print axioms SeedBlock.thenBlock
#print axioms Carried.dest
#print axioms prepare_xy
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsMillerLoop.X86_64
