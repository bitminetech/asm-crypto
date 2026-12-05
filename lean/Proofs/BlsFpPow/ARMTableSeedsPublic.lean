import Proofs.BlsFpPow.ARMCapturePublic
import Proofs.BlsFpPow.ARMCopyPublic
import Proofs.BlsFpPow.ARMTablePublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

structure SeedPublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base

private theorem SeedPublic.same_slot {base : Word} {c d : Invocation base} (same : SeedPublic c d) (i : Slot) :
    (slot c.cpu i).base = (slot d.cpu i).base := by
  rw [slot_base, slot_base]
  exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * i.val)) same.stack

private theorem SeedPublic.local_stack {base : Word} {c d : Invocation base} (same : SeedPublic c d)
    {s t : State} (left : WorkingMemory c s) (right : WorkingMemory d t) : s.sp = t.sp :=
  left.stack.trans ((congrArg (· - 912#64) same.stack).trans right.stack.symm)

private structure SeedCopy (base : Word) (site : CopySite) (ops : List Instr) (s : State) (dst src : Word) : Prop where
  pc : (runDecoded ops s).pc = base + BitVec.ofNat 64 site.offset
  live : (runDecoded ops s).status = .Running
  stack : (runDecoded ops s).sp = s.sp
  grants : CopyAccess (runDecoded ops s) dst src
  dest : pairTarget (runDecoded ops s) = dst
  source : pairSource (runDecoded ops s) = src

set_option maxRecDepth 16000 in
private theorem seed_copy_paired {base dst src : Word} {s t : State} {site : CopySite} {ops : List Instr} {offset : Nat}
    (left : SeedCopy base site ops s dst src) (right : SeedCopy base site ops t dst src)
    (fetched : Checked offset ops) (straight : checkPublicFragment [] ops = true)
    (flags : Crypto.AES128CTR.ARM64.needsFlags ops = false)
    (pcS : s.pc = base + BitVec.ofNat 64 offset) (pcT : t.pc = base + BitVec.ofNat 64 offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (sp : s.sp = t.sp) :
    ∃ events, events.length = ops.length + 6 ∧
      LinkedExecution (imageAt base) s events (runDecoded copy48 (runDecoded ops s)) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 (runDecoded ops t)) := by
  obtain ⟨first, prepS, pathS⟩ := wrapper_fragment fetched pcS codeS left.live
  obtain ⟨_, prepT, pathT⟩ := wrapper_fragment fetched pcT codeT right.live
  have publicState : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public prepS prepT publicState (by rw [flags]; intro h; contradiction) straight).1
  obtain ⟨last, count, copyS, copyT⟩ := site.paired left.pc right.pc (pathS.keeps_code codeS) (pathT.keeps_code codeT)
    left.live right.live (left.stack.trans (sp.trans right.stack.symm)) left.grants right.grants
    left.dest right.dest left.source right.source
  refine ⟨first ++ last, ?_, pathS.append copyS, trace.symm ▸ pathT.append copyT⟩
  rw [List.length_append, prepS.event_count, count]

private theorem seed_one_control {base : Word} (c : Invocation base) (work : WorkingMemory c (captured c.cpu)) :
    SeedCopy base .tableOne (pointAtOne 40 48) (captured c.cpu) (slot c.cpu 1).base (oneArea base).base := by
  have cap := captured_fields c.cpu
  have start : (captured c.cpu).pc = base + BitVec.ofNat 64 40 := cap.pc.trans (congrArg (· + 40#64) c.pc)
  have ptr := one_pointers_full (captured c.cpu) base 40 48 start (by decide)
  have w := work.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p hit => c.constantsDisjoint p (.inr hit.1) (.inl hit.2)
  refine ⟨?_, ptr.status.trans (cap.status.trans c.live), ptr.stack,
    CopyAccess.stack_from_external c w 1 (oneArea base).base c.validOne apart c.oneRead, ?_, ptr.source⟩
  · rw [ptr.pc, start, BitVec.add_assoc]; rfl
  · rw [ptr.target, cap.stack, slot_base]; rfl

private theorem seed_base_control {base : Word} (c : Invocation base) {s : State} (first : OneSeed c s) :
    SeedCopy base .tableBase pointAtBase s (slot c.cpu 2).base (inputArea c.cpu).base := by
  have ptr := base_pointers s
  have w := first.frame.working.move ptr.memory ptr.stack
  refine ⟨?_, ptr.status.trans first.frame.active, ptr.stack,
    CopyAccess.stack_from_external c w 2 (inputArea c.cpu).base c.validInput c.stackInput c.inputRead,
    ?_, ptr.source.trans first.input⟩
  · rw [ptr.pc, first.pc, BitVec.add_assoc]; rfl
  · rw [ptr.target, first.frame.working.stack, slot_base]; rfl

set_option maxRecDepth 16000 in
private theorem begin_table_paired {base : Word} {c d : Invocation base} {s t : State} (same : SeedPublic c d)
    (a : TableSeeds c s) (b : TableSeeds d t)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded tableInit s) ∧
      LinkedExecution (imageAt base) t events (runDecoded tableInit t) := by
  have activeS := (begin_table s).2.2.2.2.trans a.frame.active
  have activeT := (begin_table t).2.2.2.2.trans b.frame.active
  have bytes : Checked 108 tableInit := by decide +kernel
  obtain ⟨_, replayS, tailS⟩ := wrapper_fragment bytes a.pc codeS activeS
  obtain ⟨_, replayT, tailT⟩ := wrapper_fragment bytes b.pc codeT activeT
  have knowledge : PublicRegisters [] s t := ⟨a.pc.trans b.pc.symm,
    same.local_stack a.frame.working b.frame.working, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public replayS replayT knowledge (by intro impossible; contradiction) (by decide +kernel)).1
  exact ⟨_, replayS.event_count, tailS, trace.symm ▸ tailT⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem tables_begin_paired {base : Word} {c d : Invocation base} (same : SeedPublic c d) :
    ∃ events, events.length = 29 ∧ LinkedExecution (imageAt base) c.cpu events (beginTableState c.cpu) ∧
      LinkedExecution (imageAt base) d.cpu events (beginTableState d.cpu) := by
  obtain ⟨cap, capCount, capS, capT⟩ := capture_paired c d same.stack
  obtain ⟨_, _, workS⟩ := c.enter
  obtain ⟨_, _, workT⟩ := d.enter
  have oneS := seed_one_control c workS
  have oneT : SeedCopy base .tableOne (pointAtOne 40 48) (captured d.cpu) (slot c.cpu 1).base (oneArea base).base := by
    rw [same.same_slot 1]; exact seed_one_control d workT
  have capPC (a : Invocation base) : (captured a.cpu).pc = base + BitVec.ofNat 64 40 :=
    (captured_fields a.cpu).pc.trans (congrArg (· + 40#64) a.pc)
  obtain ⟨one, oneCount, onePathS, onePathT⟩ := seed_copy_paired oneS oneT (by decide +kernel) (by decide +kernel) rfl
    (capPC c) (capPC d) (capS.keeps_code c.wrapperLoaded) (capT.keeps_code d.wrapperLoaded)
    (same.local_stack workS workT)
  have firstS := capS.append onePathS
  have firstT := capT.append onePathT
  obtain ⟨_, _, seedS⟩ := seed_one_exact c
  obtain ⟨_, _, seedT⟩ := seed_one_exact d
  have nextS := seed_base_control c seedS
  have nextT : SeedCopy base .tableBase pointAtBase (oneSeedState d.cpu) (slot c.cpu 2).base (inputArea c.cpu).base := by
    rw [same.same_slot 2, same.input]; exact seed_base_control d seedT
  obtain ⟨inputEvents, inputCount, baseS, baseT⟩ := seed_copy_paired nextS nextT (by decide +kernel) (by decide +kernel) rfl
    seedS.pc seedT.pc (firstS.keeps_code c.wrapperLoaded) (firstT.keeps_code d.wrapperLoaded)
    (same.local_stack seedS.frame.working seedT.frame.working)
  have frontS := firstS.append baseS
  have frontT := firstT.append baseT
  obtain ⟨_, _, a⟩ := seed_table_exact c
  obtain ⟨_, _, b⟩ := seed_table_exact d
  obtain ⟨last, lastCount, tailS, tailT⟩ := begin_table_paired same a b (frontS.keeps_code c.wrapperLoaded) (frontT.keeps_code d.wrapperLoaded)
  refine ⟨((cap ++ one) ++ inputEvents) ++ last, ?_, frontS.append tailS, frontT.append tailT⟩
  simp only [List.length_append, capCount, oneCount, inputCount, lastCount]
  rfl

end Crypto.BlsFpPow.ARM64
