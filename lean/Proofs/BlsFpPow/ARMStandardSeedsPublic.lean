import Proofs.BlsFpPow.ARMStandardSeedsExact
import Proofs.BlsFpPow.ARMStandardCapturePublic
import Proofs.BlsFpPow.ARMStandardCopyPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess fullStack tableInit begin_table)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)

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

private theorem external_access {base : Word} (c : Invocation base) {s : State} (slotNum : Slot) (src : Region)
    (work : WorkingMemory c s) (valid : src.Valid) (size : src.bytes = 48)
    (away : (fullStack c.cpu).Disjoint src) (readable : ∀ p, src.Contains p → c.cpu.mem.canRead p 1 = true) :
    CopyAccess s (slot c.cpu slotNum).base src.base := by
  have separate : (slot c.cpu slotNum).Disjoint src := fun p h => away p ⟨slot_in_stack c slotNum h.1, h.2⟩
  have srcEq : copiedRegion src.base 6 = src := by cases src; simp_all [copiedRegion]
  have srcValid : (copiedRegion src.base 6).Valid := srcEq.symm ▸ valid
  have srcAway : (slot c.cpu slotNum).Disjoint (copiedRegion src.base 6) := srcEq.symm ▸ separate
  refine ⟨slot_valid c slotNum, srcValid, .inr srcAway, ?_, ?_⟩
  · intro k
    exact work.readable _ _ (caller_region_read _ _ valid readable _ _ (by rw [size]; have := k.isLt; omega))
  · intro k
    exact work.stackWrite _ (slot_valid c slotNum) (fun _ => slot_in_stack c slotNum) _ (by change _ ≤ 48; have := k.isLt; omega)

private structure SeedCopy (base : Word) (offset : Nat) (ops : List Instr) (s : State) (dst src : Word) : Prop where
  pc : (runDecoded ops s).pc = base + BitVec.ofNat 64 offset
  live : (runDecoded ops s).status = .Running
  stack : (runDecoded ops s).sp = s.sp
  grants : CopyAccess (runDecoded ops s) dst src
  dest : pairTarget (runDecoded ops s) = dst
  source : pairSource (runDecoded ops s) = src

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem seed_copy_body {base dst src : Word} {s t : State} {offset : Nat}
    (fetched : Checked offset copy48)
    (pcS : s.pc = base + BitVec.ofNat 64 offset) (pcT : t.pc = base + BitVec.ofNat 64 offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (left : CopyAccess s dst src) (right : CopyAccess t dst src)
    (toS : pairTarget s = dst) (toT : pairTarget t = dst) (fromS : pairSource s = src) (fromT : pairSource t = src) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 t) := by
  have effectS := left.effect toS fromS
  have effectT := right.effect toT fromT
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment fetched pcS codeS (effectS.live.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment fetched pcT codeT (effectT.live.trans liveT)
  have eq := replayS.decoded_events.trans ((copy_observations left toS fromS).trans
    ((congrArg₂ (fun pc stack => pairEventsSeries 3 pc stack src dst) (pcS.trans pcT.symm) sp).trans
      ((copy_observations right toT fromT).symm.trans replayT.decoded_events.symm)))
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem seed_copy_paired {base dst src : Word} {s t : State} {site : Nat} {ops : List Instr} {offset : Nat}
    (left : SeedCopy base site ops s dst src) (right : SeedCopy base site ops t dst src)
    (fetched : Checked offset ops) (body : Checked site copy48) (straight : checkPublicFragment [] ops = true)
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
  obtain ⟨last, count, copyS, copyT⟩ := seed_copy_body body left.pc right.pc (pathS.keeps_code codeS) (pathT.keeps_code codeT)
    left.live right.live (left.stack.trans (sp.trans right.stack.symm)) left.grants right.grants
    left.dest right.dest left.source right.source
  refine ⟨first ++ last, ?_, pathS.append copyS, trace.symm ▸ pathT.append copyT⟩
  rw [List.length_append, prepS.event_count, count]

set_option maxRecDepth 20000 in
private theorem seed_one_control {base : Word} (c : Invocation base) (work : WorkingMemory c (captured c.cpu)) :
    SeedCopy base 52 (pointAtOne 40 48) (captured c.cpu) (slot c.cpu 1).base (oneArea base).base := by
  have cap := captured_fields c.cpu
  have start : (captured c.cpu).pc = base + BitVec.ofNat 64 40 := cap.pc.trans (congrArg (· + 40#64) c.pc)
  have ptr := one_pointers (captured c.cpu) base 40 48 start
  have w := work.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p hit => c.constantsDisjoint p (.inr hit.1) (.inl hit.2)
  refine ⟨?_, ptr.status.trans (cap.status.trans c.live), ptr.stack,
    external_access c 1 (oneArea base) w c.validOne rfl apart c.oneRead, ?_, ptr.source⟩
  · rw [ptr.pc, start, BitVec.add_assoc]; rfl
  · rw [ptr.target, cap.stack, slot_base]; rfl

set_option maxRecDepth 20000 in
private theorem seed_base_control {base : Word} (c : Invocation base) {s : State} (first : OneSeed c s) :
    SeedCopy base 84 basePointers s (slot c.cpu 2).base (inputArea c.cpu).base := by
  have ptr := base_pointers s
  have w := first.work.move ptr.memory ptr.stack
  refine ⟨?_, ptr.status.trans first.live, ptr.stack,
    external_access c 2 (inputArea c.cpu) w c.validInput rfl c.stackInput c.inputRead,
    ?_, ptr.source.trans first.input⟩
  · rw [ptr.pc, first.pc, BitVec.add_assoc]; rfl
  · rw [ptr.target, first.work.stack, slot_base]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem begin_table_paired {base : Word} {c d : Invocation base} {s t : State} (same : SeedPublic c d)
    (a : TableSeeds c s) (b : TableSeeds d t)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded tableInit s) ∧
      LinkedExecution (imageAt base) t events (runDecoded tableInit t) := by
  have activeS := (begin_table s).2.2.2.2.trans a.live
  have activeT := (begin_table t).2.2.2.2.trans b.live
  obtain ⟨_, replayS, tailS⟩ := wrapper_fragment table_init_bytes a.pc codeS activeS
  obtain ⟨_, replayT, tailT⟩ := wrapper_fragment table_init_bytes b.pc codeT activeT
  have known : PublicRegisters [] s t := ⟨a.pc.trans b.pc.symm, same.local_stack a.work b.work, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨_, replayS.event_count, tailS, trace.symm ▸ tailT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem tables_begin_paired {base : Word} {c d : Invocation base} (same : SeedPublic c d) :
    ∃ outS outT events, events.length = 29 ∧ LinkedExecution (imageAt base) c.cpu events outS ∧
      LinkedExecution (imageAt base) d.cpu events outT ∧
      TableAt c outS (fpInput c) 2 ∧ TableAt d outT (fpInput d) 2 := by
  obtain ⟨cap, capCount, capS, capT⟩ := capture_paired c d same.stack
  obtain ⟨_, _, workS⟩ := enter c
  obtain ⟨_, _, workT⟩ := enter d
  have oneS := seed_one_control c workS
  have oneT : SeedCopy base 52 (pointAtOne 40 48) (captured d.cpu) (slot c.cpu 1).base (oneArea base).base := by
    rw [same.same_slot 1]; exact seed_one_control d workT
  have capPC (a : Invocation base) : (captured a.cpu).pc = base + BitVec.ofNat 64 40 :=
    (captured_fields a.cpu).pc.trans (congrArg (· + 40#64) a.pc)
  obtain ⟨one, oneCount, onePathS, onePathT⟩ := seed_copy_paired oneS oneT seed_one_pointer_bytes seed_one_copy_bytes
    (by decide +kernel) rfl (capPC c) (capPC d) (capS.keeps_code c.wrapperLoaded) (capT.keeps_code d.wrapperLoaded)
    (same.local_stack workS workT)
  have firstS := capS.append onePathS
  have firstT := capT.append onePathT
  obtain ⟨_, _, seedS⟩ := seed_one_exact c
  obtain ⟨_, _, seedT⟩ := seed_one_exact d
  have nextS := seed_base_control c seedS
  have nextT : SeedCopy base 84 basePointers (oneSeedResult d.cpu) (slot c.cpu 2).base (inputArea c.cpu).base := by
    rw [same.same_slot 2, same.input]; exact seed_base_control d seedT
  obtain ⟨inputEvents, inputCount, baseS, baseT⟩ := seed_copy_paired nextS nextT base_pointer_bytes seed_base_copy_bytes
    (by decide +kernel) rfl seedS.pc seedT.pc (firstS.keeps_code c.wrapperLoaded) (firstT.keeps_code d.wrapperLoaded)
    (same.local_stack seedS.work seedT.work)
  have frontS := firstS.append baseS
  have frontT := firstT.append baseT
  obtain ⟨_, _, seedTableS⟩ := seed_base_exact c seedS (firstS.keeps_code c.wrapperLoaded) (firstS.keeps_code c.productLoaded)
  obtain ⟨_, _, seedTableT⟩ := seed_base_exact d seedT (firstT.keeps_code d.wrapperLoaded) (firstT.keeps_code d.productLoaded)
  obtain ⟨last, lastCount, tailS, tailT⟩ := begin_table_paired same seedTableS seedTableT
    (frontS.keeps_code c.wrapperLoaded) (frontT.keeps_code d.wrapperLoaded)
  obtain ⟨_, _, tableS⟩ := start_table_exact c seedTableS (frontS.keeps_code c.wrapperLoaded)
  obtain ⟨_, _, tableT⟩ := start_table_exact d seedTableT (frontT.keeps_code d.wrapperLoaded)
  refine ⟨_, _, ((cap ++ one) ++ inputEvents) ++ last, ?_, frontS.append tailS, frontT.append tailT, tableS, tableT⟩
  simp only [List.length_append, capCount, oneCount, inputCount, lastCount]
  rfl

end Crypto.BlsFpPow.ARM64.Standard
