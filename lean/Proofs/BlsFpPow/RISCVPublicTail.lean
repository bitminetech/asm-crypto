import Proofs.BlsFpPow.RISCVFinish
import Proofs.BlsFpPow.RISCVPublicCopy
import Proofs.BlsFpPow.RISCVPlatform

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)

private theorem reload_public (lanes : List FrameSlot) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (away : ∀ lane ∈ lanes, lane.register ≠ 2#5) :
    observations (lanes.map reload) s = observations (lanes.map reload) t := by
  induction lanes generalizing s t with
  | nil => rfl
  | cons lane tail ih =>
    have nextPC : ((reload lane).step s).pc = ((reload lane).step t).pc := by
      rw [reload_effect, reload_effect]
      change s.pc + 4#64 = t.pc + 4#64
      rw [pc]
    have nextSP (v : CPU) : ((reload lane).step v).reg 2#5 = v.reg 2#5 := by
      rw [reload_effect, Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
        if_neg (Ne.symm (away lane List.mem_cons_self)), Crypto.RISCV64.reg_advance]
    have rest := ih nextPC ((nextSP _).trans (sp.trans (nextSP _).symm))
      (fun u hu => away u (List.mem_cons_of_mem _ hu))
    have here : (reload lane).accesses s = (reload lane).accesses t := by
      change [Access.fetch s.pc 4, Access.read (restoreAddress s lane) .double] =
        [Access.fetch t.pc 4, Access.read (restoreAddress t lane) .double]
      rw [pc, restoreAddress, restoreAddress, sp]
    rw [List.map_cons, observations, observations, here, rest]

set_option maxRecDepth 16500 in
theorem epilogue_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations epilogue s = observations epilogue t := by
  have kept : ∀ lane ∈ frameSlots, lane.register ≠ (2#5 : Reg) := by decide +kernel
  have reloads := reload_public frameSlots pc sp kept
  have next : (execute (frameSlots.map reload) s).pc = (execute (frameSlots.map reload) t).pc := by
    rw [(reload_frame_fields frameSlots s kept).1, (reload_frame_fields frameSlots t kept).1, pc]
  have releaseLinear : FetchLinear release := ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩
  have leaveFetch : FetchOnly leave := ⟨fun _ => rfl, by decide⟩
  have ending : observations [release, leave] (execute (frameSlots.map reload) s) =
      observations [release, leave] (execute (frameSlots.map reload) t) :=
    fetch_last_public [release] leave next (fun op h => List.mem_singleton.mp h ▸ releaseLinear) leaveFetch
  rw [epilogue, observations_append, observations_append, reloads, ending]

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  output : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem serial_result {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (path : Native base c.cpu events out) (ready : TailReady c s) (ret : Returned c s out) : SerialResult c out :=
  ⟨by rw [ret.mem]; exact ready.output, ret.pc, ret.stack, ret.saved, path.platform,
    fun p stack output => by rw [ret.mem]; exact ready.external p stack output⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4800000 in
theorem finish_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b)
    {s t : CPU} {before : List (List Access)} (prefixS : Native base a.cpu before s) (prefixT : Native base b.cpu before t)
    (valueS : Evaluated a s) (valueT : Evaluated b t) :
    ∃ outS outT events, events.length = before.length + 54 ∧ Native base a.cpu events outS ∧
      Native base b.cpu events outT ∧ SerialResult a outS ∧ SerialResult b outT := by
  let argsS := execute outputArgs s
  let argsT := execute outputArgs t
  let middleS := runCopy argsS 6
  let middleT := runCopy argsT 6
  have imagesS := prefixS.keep_images a.images
  have imagesT := prefixT.keep_images b.images
  obtain ⟨copyS, readyS, addrS⟩ := copy_output_exact a valueS imagesS
  obtain ⟨copyT, readyT, addrT⟩ := copy_output_exact b valueT imagesT
  have copied := copy_setup_public outputArgs output_linear (valueS.pc.trans valueT.pc.symm) addrS addrT
    (pub.slot 0) pub.output
  have sharedS := copyS
  have sharedT : Serial base t (copySetupEvents outputArgs s) middleT := copied.symm ▸ copyT
  have completeS := imagesS.wrapper_run copyS
  have completeT := imagesT.wrapper_run copyT
  have endS := epilogue_path a readyS.stack readyS.reads readyS.pc completeS
  have endT := epilogue_path b readyT.stack readyT.reads readyT.pc completeT
  have equal := epilogue_public (readyS.pc.trans readyT.pc.symm)
    (readyS.stack.trans (pub.local_stack.trans readyT.stack.symm))
  have retT : Serial base middleT (observations epilogue middleS) (execute epilogue middleT) := equal.symm ▸ endT
  have doneS := prefixS.append (Native.ofWrapper (sharedS.append endS))
  have doneT := prefixT.append (Native.ofWrapper (sharedT.append retT))
  refine ⟨_, _, _, ?_, doneS, doneT, serial_result doneS readyS (epilogue_result a readyS),
    serial_result doneT readyT (epilogue_result b readyT)⟩
  rw [List.length_append, List.length_append, observations_count]
  rfl

end Crypto.BlsFpPow.RISCV64
