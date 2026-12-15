import Proofs.Secp256k1LiftX.ARMFieldStep
import Proofs.Secp256k1LiftX.ARMThroughPower

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted checkStraightLine)

private theorem checked : ∀ i : CallIndex,
    checkStraightLine wrapperImage (argumentOffset i) (callArguments i) = true ∧
    branchOffset i < 2^64 ∧
    ((wrapperImage 0).readWordOff (branchOffset i)).bind Arm64.decode = some (callInstruction i) := by
  decide +kernel

def entryTrace (i : CallIndex) (s : State) := decodedEvents (callArguments i) s ++
  [instructionObservation (callInstruction i) (runDecoded (callArguments i) s)]

theorem Invocation.enter_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace} (i : CallIndex)
    (path : LinkedExecution (imageAt base) s trace u)
    (reg : Registers base s u)
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    LinkedExecution (imageAt base) u (entryTrace i u) (entered i u) ∧ EnteredCall i base u (entered i u) := by
  have entry := enter_call_effect i base u site
  refine ⟨?_,entry⟩
  let args := runDecoded (callArguments i) u
  have effect := prepare_arguments i u
  have parent := path.keeps_code (c.loaded .wrapper)
  have argsLive : args.status = .Running := effect.status.trans reg.live
  have argsPc : args.pc = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [effect.pc,site,BitVec.add_assoc,branchOffset,BitVec.ofNat_add]
  obtain ⟨events,replay⟩ := fragment_replay (checked i).1 site parent argsLive
  have before := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) replay
    (checkStraightLine_permitted (checked i).1)
  have parentArgs : (wrapperImage base).CodeLoaded args.mem := by rw [effect.memory]; exact parent
  have relative : (args.pc - base).toNat = branchOffset i := by
    rw [argsPc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (checked i).2.1]
  have fetched : (wrapperImage base).fetch args.pc = some (callInstruction i) := by
    change (((wrapperImage base).readWordOff (args.pc - base).toNat).bind Arm64.decode) = _
    rw [relative]
    exact (checked i).2.2
  have jumped : LinkedExecution (imageAt base) args
      [instructionObservation (callInstruction i) args] (entered i u) :=
    LinkedExecution.step (routine := Image.wrapper) (.call (displacement i)) argsLive fetched
      (loaded_fetch_of_fetch parentArgs fetched) (.nil _ (entry.status.trans reg.live))
  rw [replay.decoded_events] at before
  exact before.append jumped

end Crypto.Secp256k1.LiftX.ARM64
