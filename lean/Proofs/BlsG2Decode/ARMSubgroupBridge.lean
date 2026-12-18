import Proofs.BlsG2Decode.ARMPlatform
import Proofs.BlsG2Decode.ARMEntry
import Proofs.BlsG2Decode.ARMControl

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Uncompress.ARM64 (setupEvents)
open Crypto.Poly1305.ARM64 (call_state)

structure SubgroupEntry (base : Address) (s t : State) : Prop where
  pc : t.pc = subgroupBase base
  link : t.readReg64 .lr = base + 64#64
  stack : t.sp = s.sp
  point : t.readReg64 .x0 = t.sp
  flag : t.readReg64 .x1 = t.sp + 288#64
  output : t.readReg64 .x20 = s.readReg64 .x20
  platform : BlsG2MulNegX.ARM64.Platform s t
  memory : t.mem = s.mem
  live : t.status = .Running

theorem launch_subgroup {base : Address} {s : State}
    (pc : s.pc = base + 52#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ t, LinkedExecution (imageAt base) s
      (setupEvents s.sp (base + 52#64) 2 ++ [⟨base + 60#64, subgroupBase base, s.sp, s.sp, []⟩]) t ∧
      SubgroupEntry base s t := by
  let args := runDecoded subgroupArgs s
  have facts := subgroup_args_effect s
  have arguments := segment fragments.2.2.2.1 pc loaded (facts.live.trans live)
  have here : args.pc = base + 60#64 := by rw [show args.pc = s.pc + 8#64 from facts.pc, pc]; bv_omega
  obtain ⟨call, target, link⟩ := subgroup_call_step here (facts.live.trans live) (arguments.keeps_code loaded)
  have before := arguments.append call
  rw [facts.events, pc, facts.stack] at before
  refine ⟨_, before, ⟨target, link, facts.stack, ?_, ?_, ?_, subgroup_platform s, facts.memory, facts.live.trans live⟩⟩
  all_goals
    rw [subgroupCall, call_state]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.setPC]
  · exact facts.localPoint
  · exact facts.flag
  · exact facts.output

structure PredicateLoaded (s t : State) : Prop where
  flag : t.readReg64 .x9 = s.mem.read64 (s.sp + 288#64)
  output : t.readReg64 .x20 = s.readReg64 .x20
  pc : t.pc = s.pc + 4#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem predicate_effect (s : State) (aligned : s.spAligned = true)
    (read : s.mem.canRead (s.sp + 288#64) 8 = true) :
    PredicateLoaded s (runDecoded predicateLoad s) := by
  constructor <;>
    simp (config := {decide := true}) [predicateLoad, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, aligned, read]

theorem load_predicate {base : Address} {s : State}
    (pc : s.pc = base + 64#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (read : s.mem.canRead (s.sp + 288#64) 8 = true) :
    ∃ t, LinkedExecution (imageAt base) s (decodedEvents predicateLoad s) t ∧ PredicateLoaded s t := by
  have effect := predicate_effect s aligned read
  exact ⟨_, segment fragments.2.2.2.2.2.1 pc loaded (effect.live.trans live), effect⟩

#print axioms launch_subgroup
#print axioms predicate_effect
#print axioms load_predicate

end Crypto.BlsG2Decode.ARM64
