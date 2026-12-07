import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86RoundReference
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedWholeCall

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (project byteView byteView_read64 byteView_write64 decodeAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.Reference.SHA512Block (State Word)

def feedReg (i : Nat) : GPR := GPR.ofIndex ⟨8 + i % 8, by omega⟩
def hashAddress (s : Cpu) : Word := s.regs.get .rdi
def digestWordAddress (s : Cpu) (i : Nat) : Word := hashAddress s + BitVec.ofNat 64 (8 * i)
def digestAdd (i : Nat) : Instr :=
  ⟨.bin .add .q (.mem {base := some .rdi, disp := BitVec.ofNat 64 (8 * i)}) (.reg (feedReg i)),
    if i = 0 then 3 else 4⟩

def feedImage := (Crypto.SHA512Blocks.Image.X86_64.drop 318).take 8

theorem feedForward_decodes :
    feedImage.mapM (fun bytes => decodeAt bytes 0) = some ((List.range 8).map digestAdd) := by decide +kernel

private theorem digestAdd_effect (i : Nat) (s : Cpu) (live : s.ms = none) :
    let out := step (digestAdd i) s
    out.regs = s.regs ∧ out.ms = none ∧
      out.mem = s.mem.writeSize .q (digestWordAddress s i)
        (s.mem.readSize .q (digestWordAddress s i) + s.regs.get (feedReg i)) := by
  simp [digestAdd, digestWordAddress, hashAddress, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Flags.addResult, Ea.addr, Ea.offset, Value.trunc_q]

def feedForward (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step (digestAdd n) (feedForward s n)

def digestSum (s : Cpu) (i : Nat) : Word :=
  s.mem.readSize .q (digestWordAddress s i) + s.regs.get (feedReg i)

private theorem readNext (s : Cpu) (n : Nat) (bound : n < 8) :
    (writeWords (byteView s.mem) (hashAddress s) (digestSum s) n).read64 (digestWordAddress s n) =
      (byteView s.mem).read64 (digestWordAddress s n) := by
  apply read64_eq_of_cells
  intro i
  apply writeWords_outside
  rw [digestWordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

theorem feedForward_effect (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 8) :
    let out := feedForward s n
    out.regs = s.regs ∧ out.ms = none ∧
      byteView out.mem = writeWords (byteView s.mem) (hashAddress s) (digestSum s) n := by
  induction n with
  | zero => exact ⟨rfl, live, rfl⟩
  | succ n ih =>
    let mid := feedForward s n
    have known := ih (by omega)
    have step := digestAdd_effect n mid known.2.1
    refine ⟨step.1.trans known.1, step.2.1, ?_⟩
    have regs : mid.regs = s.regs := known.1
    have address : digestWordAddress mid n = digestWordAddress s n := by
      simp only [digestWordAddress, hashAddress, regs]
    have outMem : (feedForward s (n + 1)).mem = mid.mem.writeSize .q (digestWordAddress mid n)
        (mid.mem.readSize .q (digestWordAddress mid n) + mid.regs.get (feedReg n)) := step.2.2
    rw [outMem, byteView_write64, address, byteView_read64,
      show byteView mid.mem = _ from known.2.2, readNext s n (by omega), ← byteView_read64, regs]
    rfl

theorem feedForward_pc (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 8) :
    (feedForward s n).rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 4 * n - 1) := by
  induction n with
  | zero => simp [feedForward]
  | succ n ih =>
    let mid := feedForward s n
    have ready : mid.ms = none := (feedForward_effect s live n (by omega)).2.1
    have stepPC : (step (digestAdd n) mid).rip = mid.rip + BitVec.ofNat 64 (if n = 0 then 3 else 4) := by
      simp [digestAdd, step, Cpu.stopped, ready, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags]
    change (step (digestAdd n) mid).rip = _
    rw [stepPC, show mid.rip = _ from ih (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    by_cases first : n = 0 <;> simp [first] <;> omega

def inputHash (s : Cpu) : State :=
  let read i := s.mem.readSize .q (digestWordAddress s i)
  ⟨read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7⟩

theorem feedForward_words (s : Cpu) (live : s.ms = none) (i : Fin 8) :
    (feedForward s 8).mem.readSize .q (digestWordAddress s i.val) =
      ((inputHash s).addWords (workingState (project s))).words.get i := by
  rw [byteView_read64, (feedForward_effect s live 8 (by decide)).2.2]
  change (writeWords (byteView s.mem) (hashAddress s) (digestSum s) 8).read64
    (hashAddress s + BitVec.ofNat 64 (8 * i.val)) = _
  rw [writeWords_word _ _ _ 8 i.val i.isLt (by decide)]
  fin_cases i <;> rfl

theorem feedForward_outside (s : Cpu) (live : s.ms = none) (p : Word)
    (outside : 64 ≤ (p - hashAddress s).toNat) : (feedForward s 8).mem.read p = s.mem.read p := by
  change (byteView (feedForward s 8).mem).read8 p = (byteView s.mem).read8 p
  rw [(feedForward_effect s live 8 (by decide)).2.2]
  exact read8_of_cell _ (writeWords_outside _ _ _ 8 p outside)

private theorem digestAddress_transport (s t : Cpu) (equal : t.regs.get .rdi = s.regs.get .rdi) (i : Nat) :
    digestWordAddress t i = digestWordAddress s i := by
  rw [digestWordAddress, digestWordAddress, hashAddress, hashAddress, equal]

private theorem inputHash_transport (s t : Cpu) (equal : t.regs.get .rdi = s.regs.get .rdi)
    (memory : t.mem = s.mem) : inputHash t = inputHash s := by
  unfold inputHash
  simp only [memory, digestAddress_transport s t equal]

private theorem digest_transport (s t : Cpu) (block : Crypto.Reference.SHA512Block.Block)
    (live : t.ms = none) (equal : t.regs.get .rdi = s.regs.get .rdi) (memory : t.mem = s.mem)
    (proof : (inputHash s).addWords (workingState (project t)) =
      Crypto.Reference.SHA512Block.compress block (inputHash s)) (i : Fin 8) :
    (feedForward t 8).mem.readSize .q (digestWordAddress s i.val) =
      (Crypto.Reference.SHA512Block.compress block (inputHash s)).words.get i := by
  rw [← digestAddress_transport s t equal, feedForward_words t live, inputHash_transport s t equal memory, proof]

private theorem compressionAnchor (block : Crypto.Reference.SHA512Block.Block) (a b r : State)
    (anchor : a = b) (mix : a.addWords r = Crypto.Reference.SHA512Block.compress block a) :
    b.addWords r = Crypto.Reference.SHA512Block.compress block b := by
  subst b
  exact mix

private theorem keepHashAddress (s : Cpu) (live : s.ms = none)
    (index : s.regs.get .rbp = 0#64) (entryPC : canonical s.rip = true) :
    (runGroups s 10).regs.get .rdi = s.regs.get .rdi := by
  have keeps : ∀ i : Fin 8, (groupRound i.val).all
      (fun p => decide (p.1.destination ≠ .rdi)) = true := by decide +kernel
  exact runGroups_keeps_reg s live index entryPC 10 (by decide) .rdi (by decide) keeps

attribute [local irreducible] runGroups feedForward Crypto.Reference.SHA512Block.compress

private theorem runGroups_memory (s : Cpu) (live : s.ms = none)
    (index : s.regs.get .rbp = 0#64) (entryPC : canonical s.rip = true) :
    (runGroups s 10).mem = s.mem := (runGroups_effect s live index entryPC 10 (by decide)).memory

private theorem runGroups_live (s : Cpu) (live : s.ms = none)
    (index : s.regs.get .rbp = 0#64) (entryPC : canonical s.rip = true) :
    (runGroups s 10).ms = none := (runGroups_effect s live index entryPC 10 (by decide)).live

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Hash update with the message schedule and constants already in memory. -/
theorem digestAfterRounds (s : Cpu) (block : Crypto.Reference.SHA512Block.Block)
    (live : s.ms = none) (index : s.regs.get .rbp = 0#64) (entryPC : canonical s.rip = true)
    (schedule : ∀ i : Fin 80, s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      (Crypto.Reference.SHA512Block.messageSchedule block)[i.val]!)
    (table : ∀ i : Fin 80, s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Reference.SHA512Block.roundConstant i)
    (loaded : workingState (project s) = inputHash s) (i : Fin 8) :
    (feedForward (runGroups s 10) 8).mem.readSize .q (digestWordAddress s i.val) =
      (Crypto.Reference.SHA512Block.compress block (inputHash s)).words.get i := by
  have data := eighty_rounds_reference s block live index entryPC schedule table
  exact digest_transport s (runGroups s 10) block
    (runGroups_live s live index entryPC) (keepHashAddress s live index entryPC)
    (runGroups_memory s live index entryPC) (compressionAnchor block _ _ _ loaded data) i

end Crypto.SHA512Block.X86_64
