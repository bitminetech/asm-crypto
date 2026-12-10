import Proofs.Ed25519ScalarAdd.X86Code
import Proofs.Poly1305.X86Replay

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarLeaf MemoryEffect ObservedByte ReadsAgree scalar_memory_effect)

inductive LocalForm (i : Instr) : Prop where
  | scalar (attached : ScalarLeaf i)
  | select (condition : Cc) (dst : GPR) (source : Ea) (width : Nat) (unlocked : source.lock = false)
      (shape : i = ⟨.cmov condition .q dst (.mem source), width⟩)
  | selectRegister (condition : Cc) (dst source : GPR) (width : Nat)
      (shape : i = ⟨.cmov condition .q dst (.reg source), width⟩)

/-- Record the source address for memory CMOV for either flag value. -/
def dataAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .cmov _ .q _ (.mem source) =>
    some [⟨false, source.addr s (s.rip + BitVec.ofNat 64 i.len), 8⟩]
  | .cmov _ .q _ (.reg _ false) => some []
  | _ => Crypto.X86_64.dataAccesses i s

theorem scalar_accesses {s : Cpu} {i : Instr} (form : ScalarLeaf i) :
    dataAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, width⟩ := i
  obtain ⟨m, eq⟩ := form
  change op = m.op at eq
  subst op
  cases m <;> rfl

theorem local_memory_effect (s : Cpu) (m : Mem) (i : Instr) (data : List DataAccess)
    (form : LocalForm i) (live : s.ms = none) (observes : dataAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {(step i s) with mem := effect.apply m} := by
  cases form with
  | scalar safe => exact scalar_memory_effect i s m data safe (scalar_accesses safe ▸ observes) reads
  | selectRegister condition dst source width shape =>
    subst i
    refine ⟨.none, fun _ p => p.elim, ?_, ?_⟩ <;>
      simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.readOperand, Cpu.setReg,
        Cpu.setRip, Cpu.getReg, MemoryEffect.apply]
  | select condition dst source width unlocked shape =>
    subst i
    let address := source.addr s (s.rip + BitVec.ofNat 64 width)
    have observed : (⟨false, address, 8⟩ : DataAccess) ∈ data := by
      have eq : some [⟨false, address, 8⟩] = some data := observes
      rw [← Option.some.inj eq]
      exact List.mem_singleton_self _
    have load : m.readSize .q address = s.mem.readSize .q address :=
      Mem.readN_congr _ _ _ _ (fun j fits => reads _ ⟨_, observed, rfl, j, fits, rfl⟩)
    have addr : source.addr {s with mem := m} (s.rip + BitVec.ofNat 64 width) = address := rfl
    have equalValue : ({s with mem := m} : Cpu).readOperand .q (s.rip + BitVec.ofNat 64 width) (.mem source) =
        s.readOperand .q (s.rip + BitVec.ofNat 64 width) (.mem source) := by
      simp only [Cpu.readOperand, addr, Cpu.readMem, load]
      rfl
    simp only [live] at equalValue
    refine ⟨.none, fun _ p => p.elim, ?_, ?_⟩
    · simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip,
        MemoryEffect.apply]
    · simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, equalValue, MemoryEffect.apply,
        Cpu.setReg, Cpu.setRip, Cpu.getReg]

end Crypto.Ed25519.ScalarAdd.X86_64
