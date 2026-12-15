import Proofs.BlsFinalExponentiation.ARMArguments
import Proofs.BlsFinalExponentiation.ARMLinked

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt fragment_replay checkStraightLine_permitted call_state addImm)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (call_observation_public)

structure Pointers (l : Layout) (s : Arm64.State) : Prop where
  dst : s.readReg64 .x19 = l.result
  src : s.readReg64 .x20 = l.input
  work : s.readReg64 .x21 = l.work
  table : s.readReg64 .x22 = l.table

theorem Pointers.address {l : Layout} {s : Arm64.State} (h : Pointers l s) (a : Argument) :
    s.readReg64 (baseReg a) + BitVec.ofNat 64 a.offset = a.address l := by
  cases a <;> rename_i i <;> cases i <;>
    simp only [baseReg, Argument.address, Argument.base, h.src, h.dst, h.work, h.table]

structure Located (base : Word) (l : Layout) (st : Stage) (t : Arm64.State) : Prop where
  pc : t.pc = calleeBase base st.site.op
  link : t.readReg64 .lr = base + BitVec.ofNat 64 st.next
  live : t.status = .Running
  pointers : Pointers l t
  first : t.readReg64 .x0 = st.site.arg0.address l
  middle : t.readReg64 .x1 = st.site.arg1.address l
  last : ∀ a, st.site.arg2 = some a → t.readReg64 .x2 = a.address l

def entered (st : Stage) (s : Arm64.State) :=
  execute (call st.site st.call) (stateArgs st.site s)

def observations (st : Stage) (s : Arm64.State) :=
  decodedEvents (arguments st.site) s ++
    [instructionObservation (call st.site st.call) (stateArgs st.site s)]

theorem observations_length (st : Stage) (s : Arm64.State) :
    (observations st s).length = (arguments st.site).length + 1 := by
  rw [observations, List.length_append, List.length_singleton, decodedEvents_length]

private theorem branch_preserves (s : Arm64.State) (d : Word) (r : BitVec 5) (safe : r ≠ 30#5) :
    (execute (.bl d) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

private theorem branch_link (s : Arm64.State) (d : Word) :
    (execute (.bl d) s).readReg64 .lr = s.pc + 4#64 := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem dispatch {base : Word} {l : Layout} {st : Stage} {s : Arm64.State}
    (ptr : Pointers l s) (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 st.start)
    (loaded : (program base).CodeLoaded s.mem) (fits : st.call < 2 ^ 64)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 4)
    (argsCode : checkStraightLine program st.start (arguments st.site) = true)
    (jump : decodeAt program st.call = some (call st.site st.call)) :
    LinkedExecution base s (observations st s) (entered st s) ∧
    Located base l st (entered st s) ∧ (entered st s).mem = s.mem ∧ (entered st s).sp = s.sp := by
  let t := stateArgs st.site s
  let d := BitVec.ofInt 64 (st.site.op.arm64Delta - st.call)
  have eff := arguments_effect st.site s
  have atCall : t.pc = base + BitVec.ofNat 64 st.call := by
    rw [eff.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, ← stride]
    rfl
  have active : t.status = .Running := eff.live.trans live
  obtain ⟨trace, rp⟩ := fragment_replay argsCode pc loaded active
  have front : LinkedExecution base s trace t :=
    replay_linked (imageAt := Image.program base) (routine := Image.wrapper) rp (checkStraightLine_permitted argsCode)
  have back := wrapper_step atCall fits active (by rw [show t.mem = s.mem from eff.mem]; exact loaded)
    jump (.call d) active
  refine ⟨?_, ⟨call_target _ _ atCall, ?_, active, ?_, ?_, ?_, ?_⟩, eff.mem, eff.stack⟩
  · unfold observations
    rw [← rp.decoded_events]
    exact front.append back
  · change (execute (.bl d) t).readReg64 .lr = _
    rw [branch_link, atCall, next, BitVec.ofNat_add, BitVec.add_assoc]
  · exact ⟨(branch_preserves t d 19#5 (by decide)).trans (eff.dst.trans ptr.dst),
      (branch_preserves t d 20#5 (by decide)).trans (eff.left.trans ptr.src),
      (branch_preserves t d 21#5 (by decide)).trans (eff.work.trans ptr.work),
      (branch_preserves t d 22#5 (by decide)).trans (eff.table.trans ptr.table)⟩
  · exact (branch_preserves t d 0#5 (by decide)).trans (eff.src.trans (ptr.address _))
  · exact (branch_preserves t d 1#5 (by decide)).trans (eff.middle.trans (ptr.address _))
  · intro a hit
    exact (branch_preserves t d 2#5 (by decide)).trans ((eff.last _ hit).trans (ptr.address _))

theorem argument_events (site : Site) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (arguments site) s = decodedEvents (arguments site) t := by
  rw [arguments, Site.args]
  cases site.arg2 <;>
    simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses,
      addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, pc, sp, BitVec.add_assoc]

theorem observations_public (st : Stage) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : observations st s = observations st t := by
  have a := arguments_effect st.site s
  have b := arguments_effect st.site t
  unfold observations call
  rw [argument_events st.site pc sp, call_observation_public _
    (a.pc.trans (by rw [pc, ← b.pc])) (a.stack.trans (sp.trans b.stack.symm))]

end Crypto.BlsFinalExponentiation.ARM64
