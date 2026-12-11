import Proofs.X25519.RISCV64AffineReplay
import Proofs.X25519.RISCV64PublicCalls
import Proofs.X25519Invert.RISCV64Trace

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

namespace InversePublic

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Crypto.X25519.Invert.RISCV64

private theorem beginning {base : Addr} (s : CPU) (entry : s.pc = base)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s) (regions : EntryRegions s) :
    LinkedReplay base s
      (observations save s ++ observations initializeBody (execute save s)) (entryHead s) ∧
    (entryHead s).pc = base + 0x2e#64 ∧
    (entryHead s).reg 18#5 = 254#64 ∧
    (entryHead s).reg 2#5 = s.reg 2#5 - 176#64 ∧
    (entryHead s).reg 9#5 = s.reg 11#5 ∧
    (entryHead s).reg 19#5 = s.reg 10#5 ∧ StackGrants (entryHead s) := by
  let before := execute save s
  have pc : s.pc = Crypto.X25519.Invert.RISCV64.Routine.invert.address base + BitVec.ofNat 64 0 := by
    simpa only [Crypto.X25519.Invert.RISCV64.Routine.address, Crypto.X25519.Invert.RISCV64.Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry
  have savePath := fragment_replay boundary_decodes.1 pc code (rights.permits .invert) (entry_save_grants s regions)
  obtain ⟨pc0, sp0, _, registers⟩ := saved_effect s
  have position : before.pc = Crypto.X25519.Invert.RISCV64.Routine.invert.address base + BitVec.ofNat 64 0x1c := by
    simpa only [Crypto.X25519.Invert.RISCV64.Routine.address, Crypto.X25519.Invert.RISCV64.Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 0x1c = 28#64 from rfl] using pc0.trans (congrArg (· + 28#64) entry)
  have copyPath := fragment_replay boundary_decodes.2.1 position (savePath.keeps_code code)
    ((savePath.keeps_code_rights rights).permits .invert) (initialize_grants s regions)
  obtain ⟨_, stack, dest, input, count, pc1⟩ := initialization_effect before
  have ready : (entryHead s).pc = base + 0x2e#64 := by
    change (execute initializeBody before).pc = _
    rw [pc1, position, Crypto.X25519.Invert.RISCV64.Routine.address, Crypto.X25519.Invert.RISCV64.Routine.offset, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨savePath.append copyPath, ready, count, stack.trans sp0, dest.trans (registers _ (by decide)),
    input.trans (registers _ (by decide)), entry_grants s regions⟩

private theorem pair_registers {s t : CPU} {first second : Reg}
    (pc : s.pc = t.pc) (one : s.reg first = t.reg first) (two : s.reg second = t.reg second) :
    PublicFlow [first, second] s t := by
  refine ⟨pc, ?_⟩
  intro reg included
  simp only [List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl
  · exact one
  · exact two

theorem observes_public {base : Addr} {a b : CPU} (align : base.toNat % 8 = 0)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] a b)
    (entryA : a.pc = base) (entryB : b.pc = base)
    (imagesA : LinkedCodeLoaded base a.mem) (imagesB : LinkedCodeLoaded base b.mem)
    (codeA : CodeRights base a) (codeB : CodeRights base b) (tableA : TableLoaded base a.mem)
    (tableB : TableLoaded base b.mem) (areaA : EntryRegions a) (areaB : EntryRegions b) :
    boundaryEvents a = boundaryEvents b := by
  obtain ⟨prefixA, pcA, countA, spA, destA, srcA, grantsA⟩ := beginning a entryA imagesA codeA areaA
  obtain ⟨prefixB, pcB, countB, spB, destB, srcB, grantsB⟩ := beginning b entryB imagesB codeB areaB
  have stack := same.regs 2#5 (by decide)
  have source := srcA.trans ((same.regs 10#5 (by decide)).trans srcB.symm)
  have result := same.regs 11#5 (by decide)
  have headSP := spA.trans ((congrArg (· - 176#64) stack).trans spB.symm)
  have savedCodeA := prefixA.keeps_code imagesA
  have savedCodeB := prefixB.keeps_code imagesB
  have rightsA := prefixA.keeps_code_rights codeA
  have rightsB := prefixB.keeps_code_rights codeB
  have heldTableA := prefixA.keeps_table tableA
  have heldTableB := prefixB.keeps_table tableB
  have loop := loop_public _ _ 254 (by decide) pcA pcB countA countB headSP source savedCodeA savedCodeB rightsA rightsB
    heldTableA heldTableB align grantsA grantsB
  obtain ⟨_, endA, _, frameA⟩ := loop_execution _ 254 (by decide) pcA countA savedCodeA rightsA heldTableA align grantsA
  obtain ⟨_, endB, _, frameB⟩ := loop_execution _ 254 (by decide) pcB countB savedCodeB rightsB heldTableB align grantsB
  have doneSP := frameA.stack.trans (headSP.trans frameB.stack.symm)
  have doneDst := frameA.destination.trans (destA.trans (result.trans (destB.symm.trans frameB.destination.symm)))
  have endStackA := frameA.stack.trans spA
  have endStackB := frameB.stack.trans spB
  have endDstA := frameA.destination.trans destA
  have endDstB := frameB.destination.trans destB
  have outA := finish_effect (bodyEnd a) (output_separation a (bodyEnd a) areaA endStackA endDstA)
  have outB := finish_effect (bodyEnd b) (output_separation b (bodyEnd b) areaB endStackB endDstB)
  have samePC : (bodyEnd a).pc = (bodyEnd b).pc := endA.trans endB.symm
  have finishFlow : PublicFlow [2#5, 9#5] (bodyEnd a) (bodyEnd b) := pair_registers samePC doneSP doneDst
  have retPC := outA.2.2.1.trans ((congrArg (· + 24#64) samePC).trans outB.2.2.1.symm)
  have retSP := outA.2.1.trans (doneSP.trans outB.2.1.symm)
  have restoreFlow : PublicFlow [2#5] (execute finish (bodyEnd a)) (execute finish (bodyEnd b)) :=
    ⟨retPC, fun r inside => by simp only [List.mem_singleton] at inside; subst r; exact retSP⟩
  unfold boundaryEvents
  rw [entry_public same, loop, finish_public finishFlow, restore_public restoreFlow]

end InversePublic

theorem inverse_events_agree {base : Addr} {s t : CPU}
    (pcA : s.pc = base + 428#64) (pcB : t.pc = base + 428#64)
    (align : base.toNat % 8 = 0) (stack : s.reg 2 = t.reg 2)
    (imagesA : NativeImages base s) (imagesB : NativeImages base t) (areaA : InverseArea s) (areaB : InverseArea t)
    (tableA : Crypto.X25519.Invert.RISCV64.TableLoaded (inverseBase base) s.mem)
    (tableB : Crypto.X25519.Invert.RISCV64.TableLoaded (inverseBase base) t.mem) :
    callEvents inverseSite s ++ Crypto.X25519.Invert.RISCV64.boundaryEvents (called inverseSite s) =
      callEvents inverseSite t ++ Crypto.X25519.Invert.RISCV64.boundaryEvents (called inverseSite t) := by
  have even : base.toNat % 2 = 0 := by omega
  have inherited : (inverseBase base).toNat % 8 = 0 := by
    unfold inverseBase
    rw [BitVec.toNat_add]
    change (base.toNat + 720) % 2 ^ 64 % 8 = 0
    omega
  let a := call_effect base inverseSite s pcA
  let b := call_effect base inverseSite t pcB
  have entryA : (called inverseSite s).pc = inverseBase base := a.target
  have entryB : (called inverseSite t).pc = inverseBase base := b.target
  have shared : PublicFlow [0#5, 2#5, 10#5, 11#5] (called inverseSite s) (called inverseSite t) := by
    refine ⟨entryA.trans entryB.symm, ?_⟩
    intro reg held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl
    · rfl
    · exact a.stack.trans (stack.trans b.stack.symm)
    · have x : (called inverseSite s).reg 10 = s.reg 2 + 96#64 := a.arguments 0 .z2 rfl
      have y : (called inverseSite t).reg 10 = t.reg 2 + 96#64 := b.arguments 0 .z2 rfl
      exact x.trans ((congrArg (· + 96#64) stack).trans y.symm)
    · have x : (called inverseSite s).reg 11 = s.reg 2 + 480#64 := a.arguments 1 .temp rfl
      have y : (called inverseSite t).reg 11 = t.reg 2 + 480#64 := b.arguments 1 .temp rfl
      exact x.trans ((congrArg (· + 480#64) stack).trans y.symm)
  have proof {inlet : CPU} (effect : CallEffect base inverseSite inlet) (code : NativeImages base inlet) :
      Crypto.X25519.Invert.RISCV64.CodeRights (inverseBase base) (called inverseSite inlet) := by
    have old := code.inverse_grants even
    refine ⟨fun r => ⟨(old.permits r).align, ?_⟩⟩
    rw [effect.memory]
    exact (old.permits r).executable
  have agrees := InversePublic.observes_public inherited shared entryA entryB
    (a.memory ▸ imagesA.linked_inverse) (b.memory ▸ imagesB.linked_inverse) (proof a imagesA) (proof b imagesB)
    (a.memory ▸ tableA) (b.memory ▸ tableB) (entry_regions a areaA) (entry_regions b areaB)
  unfold callEvents
  rw [call_trace_agrees inverseSite (pcA.trans pcB.symm), agrees]

end Crypto.X25519.Ladder.RISCV64
