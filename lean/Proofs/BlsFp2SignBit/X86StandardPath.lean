import Proofs.BlsFp2SignBit.X86StandardTail

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.HMACSHA256.X86_64 (returnCode rangeEvents)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

variable {base : Val} (c : Invocation base)

def events (middle beforeTail : Cpu) (firstSign secondSign : List Event) : List Event :=
  (observations beforeFirst c.cpu ++ [callEvent (entered c.cpu) firstCall]) ++
    firstSign ++ (observations beforeSecond middle ++ [callEvent (secondArgs middle) secondCall]) ++
    secondSign ++ (observations selectSign beforeTail ++ observations (returnCode 8 4) (selectedState beforeTail))

structure Path (c : Invocation base) (middle beforeTail : Cpu) (firstSign secondSign : List Event) : Prop where
  first : ChildPoint c false (calledFirst c)
  second : ChildPoint c true (calledSecond c middle)
  firstTrace : ComponentTrace first firstSign
  secondTrace : ComponentTrace second secondSign
  middleReady : AfterFirst c middle
  tailReady : BeforeSelect c beforeTail
  selection : SelectResult c beforeTail (selectedState beforeTail)
  result : TailResult c (finished beforeTail)
  replay : LinkedReplay (family base) c.authority c.cpu (events c middle beforeTail firstSign secondSign) (finished beforeTail)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem native_path : ∃ middle beforeTail firstSign secondSign, Path c middle beforeTail firstSign secondSign := by
  obtain ⟨_, start, firstPoint, rfl⟩ := first_native c
  obtain ⟨s, firstSign, left, a, firstTrace⟩ := firstPoint.native
  have ready := first_returns a
  obtain ⟨_, next, secondPoint, rfl⟩ := second_native (start.append left) ready
  obtain ⟨t, secondSign, right, b, secondTrace⟩ := secondPoint.native
  have mid := (start.append left).append next
  have beforeTail := mid.append right
  have values := second_returns ready a b start mid
  have selected := select_result values beforeTail
  obtain ⟨_, suffix, result, rfl⟩ := tail_native beforeTail selected
    (fun _ seen _ access p byte => select_grants values seen access p byte) values.ip (saved_value ready a b selected)
  have path := beforeTail.append suffix
  exact ⟨s, t, firstSign, secondSign, ⟨firstPoint, secondPoint, firstTrace, secondTrace, ready, values, selected, result,
    by simpa only [events, List.append_assoc] using path⟩⟩

theorem observation_count (code : List Instr) (s : Cpu) : (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observations, rangeEvents, List.length_cons, ih]

theorem ComponentTrace.length_le {upper : Bool} {actual : Cpu} {g : ChildPoint c upper actual}
    {seen : List Event} (trace : ComponentTrace g seen) : seen.length ≤ Crypto.BlsFpSignBit.X86_64.StandardCall.stepBound := by
  obtain ⟨_, _, _, path, rfl⟩ := trace
  simp only [Crypto.BlsFpSignBit.X86_64.StandardCall.events, List.length_append, List.length_singleton, observation_count,
    path.child.wrapper.event_count, path.child.inner.event_count, path.child.tail.event_count,
    Crypto.BlsFpSignBit.X86_64.StandardCall.stepBound, Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound, Nat.le_refl]

def stepBound : Nat := beforeFirst.length + 1 + beforeSecond.length + 1 + selectSign.length + (returnCode 8 4).length +
  2 * Crypto.BlsFpSignBit.X86_64.StandardCall.stepBound

theorem Path.length_le {s t : Cpu} {firstSign secondSign : List Event} (path : Path c s t firstSign secondSign) :
    (events c s t firstSign secondSign).length ≤ stepBound := by
  have first := path.firstTrace.length_le
  have second := path.secondTrace.length_le
  simp only [events, List.length_append, List.length_singleton, observation_count, stepBound]
  omega

end Crypto.BlsFp2SignBit.X86_64.StandardCall
