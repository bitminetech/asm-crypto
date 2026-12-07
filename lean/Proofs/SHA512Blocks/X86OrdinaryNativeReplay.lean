import Proofs.SHA512Blocks.X86OrdinaryLinkedAuthority
import Proofs.SHA512Blocks.X86OrdinaryUpperFrame

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (entry init update final)
open Crypto.X86_64 (Event)

private theorem wrapperFragment {base : Val} {rights : Authority} {s t : Cpu}
    (run : WrapperPath base rights s t) : LinkedPath base rights s t := by
  obtain ⟨_, events, replay⟩ := run
  exact ⟨events, LinkedReplay.fromScalar (routine := .wrapper) (by intro; simp [routineFetch, Routine.address, Routine.offset, Routine.image]) replay⟩

private theorem updateFragment {base : Val} {rights : Authority} {s t : Cpu}
    (run : RepairedUpdatePath (base + 176#64) rights s t) : LinkedPath base rights s t := by
  obtain ⟨_, events, replay⟩ := run
  exact ⟨events, LinkedReplay.fromScalar (routine := .update) (by intro; rfl) replay⟩

private theorem finalFragment {base : Val} {rights : Authority} {s t : Cpu}
    (run : RepairedFinalPath (base + 496#64) rights s t) : LinkedPath base rights s t := by
  obtain ⟨_, events, replay⟩ := run
  exact ⟨events, LinkedReplay.fromScalar (routine := .final) (by intro; rfl) replay⟩

private theorem wrapperCall {base : Val} {rights : Authority} {s : Cpu} {disp : Val}
    (view : MachineSeedCallView seedDecode entry base rights s (step (seedCall disp) s) disp) :
    LinkedPath base rights s (step (seedCall disp) s) :=
  ⟨_, linkedCall (routine := .wrapper) (by intro; simp [routineFetch, Routine.address, Routine.offset, Routine.image]) view⟩

private theorem updateCall {base : Val} {rights : Authority} {s : Cpu} {disp : Val}
    (view : MachineSeedCallView seedDecode update (base + 176#64) rights s (step (seedCall disp) s) disp) :
    LinkedPath base rights s (step (seedCall disp) s) :=
  ⟨_, linkedCall (routine := .update) (by intro; rfl) view⟩

private theorem finalCall {base : Val} {rights : Authority} {s : Cpu} {disp : Val}
    (view : MachineSeedCallView seedDecode final (base + 496#64) rights s (step (seedCall disp) s) disp) :
    LinkedPath base rights s (step (seedCall disp) s) :=
  ⟨_, linkedCall (routine := .final) (by intro; rfl) view⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem ordinaryUpdateLinked {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth)
    (run : RepairedUpdate (base + 176#64) (logicalAuthority base s m extent) (updateEntry s) (tailLength m)) :
    LinkedPath base (logicalAuthority base s m extent) (updateEntry s)
      (tailReturned (afterBlocks (updateEntry s)) (tailLength m)) := by
  let u := updateEntry s
  let ready := noBlocks u
  let after := afterBlocks u
  let core := compressorEntry u
  let n := blockCount u
  let rights := logicalAuthority base s m extent
  have head : LinkedPath base rights u ready := updateFragment run.front
  have close : LinkedPath base rights after (tailReturned after (tailLength m)) := updateFragment run.close
  have middle : LinkedPath base rights ready after := by
    by_cases empty : n = 0#64
    · have atTail : after = ready := if_pos empty
      exact atTail.symm ▸ ⟨[], LinkedReplay.nil _⟩
    · have begin := run.blocks empty
      obtain ⟨ops, events, compressor⟩ := begin.compression
      have frame := ordinaryBlockDispatch caller empty
      have middle : LinkedPath base rights ready (returned n.toNat core) :=
        (updateFragment begin.arguments).trans ((updateCall begin.dispatch).trans
          ⟨events, linkedCompressor compressor frame.pc (updateCoreAuthority caller empty)⟩)
      have atTail : after = returned n.toNat core := if_neg empty
      exact atTail.symm ▸ middle
  exact head.trans (middle.trans close)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem ordinaryFinalLinked {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth)
    (run : FinalPath (base + 496#64) (logicalAuthority base s m extent)
      (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) :
    LinkedPath base (logicalAuthority base s m extent) (arbitraryFinalEntry s (ordinaryLength m))
      (arbitraryFinalized s (ordinaryLength m)) := by
  let n := ordinaryLength m
  let f := arbitraryFinalEntry s n
  let chosen := selected f n
  let close := finalLengthSite f n
  let rights := logicalAuthority base s m extent
  have opened : LinkedPath base rights f chosen := finalFragment run.pad
  have middle : LinkedPath base rights chosen close := by
    by_cases short : n.toNat % 128 < 112
    · have noExtra : close = chosen := if_pos short
      exact noExtra.symm ▸ ⟨[], LinkedReplay.nil _⟩
    · have long : 112 ≤ n.toNat % 128 := Nat.le_of_not_gt short
      have runExtra := run.extra long
      have bound : 112 ≤ tailLength m := (ordinaryTailLength caller) ▸ long
      have placement := ordinaryExtraDispatch caller bound
      obtain ⟨ops, events, compression⟩ := runExtra.core
      have done : LinkedPath base rights chosen (cleared chosen) :=
        (finalFragment runExtra.args).trans ((finalCall runExtra.call).trans
          ((show LinkedPath base rights (extraEntry chosen) (extraReturned chosen) from
            ⟨events, linkedCompressor compression placement.geometry.pc (finalCoreAuthority caller placement.geometry)⟩).trans
            (finalFragment runExtra.close)))
      have same : close = cleared chosen := if_neg short
      exact same.symm ▸ done
  obtain ⟨ops, events, compression⟩ := run.core
  have last := ordinaryLastDispatch caller
  have tail : LinkedPath base rights close (arbitraryFinalized s n) :=
    (finalFragment run.prepare).trans ((finalCall run.call).trans
      ((show LinkedPath base rights (lastEntry close) (lastReturned close) from
          ⟨events, linkedCompressor compression last.dispatch.geometry.pc (finalCoreAuthority caller last.dispatch.geometry)⟩).trans
        (finalFragment run.close)))
  exact opened.trans (middle.trans tail)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryLinkedReplay {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    LinkedPath base (logicalAuthority base s m extent) s (arbitraryDone s (ordinaryLength m)) := by
  let n := ordinaryLength m
  let rights := logicalAuthority base s m extent
  have run := (ordinaryWrapperReturn caller).path
  obtain ⟨initEvents, initRun⟩ := run.init
  have initializer : LinkedPath base rights (initEntry s) (initialized s) :=
    ⟨initEvents, LinkedReplay.fromMultiply (routine := .init) (by intro; rfl) initRun⟩
  have start := (wrapperFragment run.setup).trans ((wrapperCall run.callInit).trans initializer)
  have args := (wrapperFragment run.prepareUpdate).trans (wrapperCall run.callUpdate)
  have t : n.toNat % 128 = tailLength m := ordinaryTailLength caller
  have phase : RepairedUpdate (base + 176#64) rights (updateEntry s) (tailLength m) := t ▸ run.update
  have closed := ordinaryUpdateLinked caller phase
  have actual : arbitraryUpdated s n = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) t
  have fullUpdate : LinkedPath base rights (updateEntry s) (arbitraryUpdated s n) := actual.symm ▸ closed
  have lastArgs := (wrapperFragment run.prepareFinal).trans (wrapperCall run.callFinal)
  have finish := (ordinaryFinalLinked caller run.finalize).trans (wrapperFragment run.ret)
  exact start.trans (args.trans (fullUpdate.trans (lastArgs.trans finish)))

end Crypto.SHA512Blocks.X86_64.Caller
