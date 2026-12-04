import Proofs.KzgFrToBytes.ARMFinish
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay LinkedOperation checkStraightLine_permitted fragment_replay local_codeLoaded routineImage)

inductive Image where
  | wrapper | canonical | multiply

def imageAt (base : Word) : Image → Arm64.Program
  | .wrapper => codeImage base
  | .canonical => Crypto.Kzg.FrCanonical.ARM64.codeImage (canonicalBase base)
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrCanonical.ARM64.multiplyBase (canonicalBase base))

private def childImage : Crypto.Kzg.FrCanonical.ARM64.Image → Image
  | .canonical => .canonical
  | .multiply => .multiply

private theorem child_image_eq (base : Word) (r : Crypto.Kzg.FrCanonical.ARM64.Image) :
    imageAt base (childImage r) = Crypto.Kzg.FrCanonical.ARM64.imageAt (canonicalBase base) r := by cases r <;> rfl

private theorem lift_child {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (Crypto.Kzg.FrCanonical.ARM64.imageAt (canonicalBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction path with
  | nil _ live => exact .nil _ live
  | @step _ _ _ routine _ allowed live site fetched _ ih =>
    exact .step (routine := childImage routine) allowed live (by rwa [child_image_eq]) (by rwa [child_image_eq]) ih

private theorem linked_keeps_code {base : Word} {s t : State} {events : List InstructionObservation} {saved : Arm64.Program}
    (path : LinkedExecution (imageAt base) s events t) (loaded : saved.CodeLoaded s.mem) : saved.CodeLoaded t.mem := by
  induction path with
  | nil => exact loaded
  | @step s _ op _ _ admitted _ _ _ _ ih =>
    apply ih
    cases admitted with
    | localStep allowed => exact local_codeLoaded op allowed s loaded
    | call displacement => exact loaded

set_option maxRecDepth 32768 in
private theorem fetched_branch {base : Word} (c : Invocation base)
    (live : (entered c.cpu).status = .Running) (loaded : (codeImage base).CodeLoaded (entered c.cpu).mem) :
    LinkedExecution (imageAt base) (entered c.cpu) [instructionObservation call (entered c.cpu)] (called c.cpu) := by
  have atCall : (entered c.cpu).pc = base + BitVec.ofNat 64 arm64CallOffset := by
    rw [(entry_facts c.cpu).pc, c.pc]
    rfl
  have offset : ((entered c.cpu).pc - base).toNat = arm64CallOffset := by
    rw [atCall, address_delta]
    rfl
  have declared : (codeImage base).fetch (entered c.cpu).pc = some call := by
    change (((codeImage base).readWordOff ((entered c.cpu).pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    change Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) arm64CallOffset = some call
    decide +kernel
  have jump : Crypto.ChaCha20.ARM64.execute call (entered c.cpu) = called c.cpu := rfl
  have next : (Crypto.ChaCha20.ARM64.execute call (entered c.cpu)).status = .Running :=
    (congrArg State.status jump).trans c.call_facts.live
  have edge : LinkedExecution (imageAt base) (entered c.cpu) [instructionObservation call (entered c.cpu)]
      (Crypto.ChaCha20.ARM64.execute call (entered c.cpu)) :=
    LinkedExecution.step (imageAt := imageAt base) (routine := Image.wrapper) (.call _) live declared
      (loaded_fetch_of_fetch loaded declared) (.nil _ next)
  exact jump ▸ edge

structure Path {base : Word} (c : Invocation base) (entry first product last encode exit : List InstructionObservation) : Prop where
  entryProof : Replay (codeImage base) c.cpu beforeCall entry (entered c.cpu)
  child : Crypto.Kzg.FrCanonical.ARM64.Path c.child first product last
  encoding : Replay (codeImage base) (childFinish c) encodeCode encode (encoded (childFinish c))
  tail : Replay (codeImage base) (encoded (childFinish c)) restore exit (finished c)
  linked : LinkedExecution (imageAt base) c.cpu
    (entry ++ [instructionObservation call (entered c.cpu)] ++
      (first ++ [instructionObservation Crypto.Kzg.FrCanonical.ARM64.call (Crypto.Kzg.FrCanonical.ARM64.entered c.child.cpu)] ++
        product ++ last) ++ encode ++ exit) (finished c)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem Invocation.native_path {base : Word} (c : Invocation base)
    {first product last : List InstructionObservation}
    (nested : Crypto.Kzg.FrCanonical.ARM64.Path c.child first product last)
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
    (enc : EncodingFacts (childFinish c)) (returned : ReturnFacts c) :
    ∃ entry encode exit, Path c entry first product last encode exit := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  have live := (entry_facts c.cpu).live.trans c.live
  obtain ⟨entry, start⟩ := fragment_replay prefix_decodes pc c.image ((congrArg State.status c.enters).trans live)
  rw [c.enters] at start
  have entryAllowed := checkStraightLine_permitted prefix_decodes
  have loaded := start.keeps_code entryAllowed c.image
  have childCode := c.preserves_code c.image
  have middle := lift_child (base := base) nested.linked
  have loadedForEncode := linked_keeps_code middle childCode
  have atEncode := (c.child_return result).1
  have encodeLive := enc.status.trans result.running
  obtain ⟨encode, encoding⟩ := fragment_replay encode_decodes atEncode loadedForEncode encodeLive
  have encodeAllowed := checkStraightLine_permitted encode_decodes
  have loadTail := encoding.keeps_code encodeAllowed loadedForEncode
  have atTail : (encoded (childFinish c)).pc = base + BitVec.ofNat 64 76 := by
    rw [enc.pc, atEncode, BitVec.add_assoc]
    rfl
  obtain ⟨exit, tail⟩ := fragment_replay restore_decodes atTail loadTail returned.status
  have left := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) start entryAllowed
  have edge := fetched_branch c live loaded
  have encodeRun := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) encoding encodeAllowed
  have right := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) tail
    (checkStraightLine_permitted restore_decodes)
  exact ⟨entry, encode, exit, start, nested, encoding, tail, (((left.append edge).append middle).append encodeRun).append right⟩

end Crypto.Kzg.FrToBytes.ARM64
