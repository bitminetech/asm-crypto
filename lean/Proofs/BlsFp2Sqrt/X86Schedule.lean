import Proofs.BlsFp2Sqrt.X86Replay

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000

private theorem prefix_bound (before after : List (Array UInt8)) :
    byteLength before ≤ byteLength (before ++ after) := by
  simp only [byteLength, List.flatMap_append, List.length_append]
  omega

private theorem partition : wrapperBytes = instructionBytes ++ wrapperBytes.drop 170 :=
  (List.take_append_drop 170 wrapperBytes).symm

private theorem wrapper_prefix {p : Nat} (fits : p < byteLength instructionBytes) :
    p < byteLength wrapperBytes := by
  rw [partition]
  exact Nat.lt_of_lt_of_le fits (prefix_bound _ _)

private theorem loaded_prefix {base : Val} {s : Cpu} {before after : List (Array UInt8)}
    (full : loaded (before ++ after) base s) : loaded before base s := by
  intro j fits
  have matchByte := full j (Nat.lt_of_lt_of_le fits (prefix_bound before after))
  have bound : j < ((before.flatMap Array.toList) ++ (after.flatMap Array.toList)).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le fits (Nat.le_add_right _ _)
  rw [matchByte, List.flatMap_append]
  rw [getElem!_pos ((before.flatMap Array.toList) ++ (after.flatMap Array.toList)) j bound,
    getElem!_pos (before.flatMap Array.toList) j fits, List.getElem_append_left fits]

theorem loaded_wrapper_view {base : Val} {s : Cpu} (full : loaded wrapperBytes base s) :
    loaded instructionBytes base s := by
  rw [partition] at full
  exact loaded_prefix full

theorem loaded_wrapper {base : Val} (c : Invocation base) :
    loaded instructionBytes base c.cpu := loaded_wrapper_view (c.loaded .wrapper)

theorem wrapper_rights {base : Val} (c : Invocation base) :
    Crypto.X86_64.Linked.CodeAuthority instructionBytes base c.authority :=
  ⟨fun j fits => (c.codeRights .wrapper).code j (wrapper_prefix fits), (c.codeRights .wrapper).separate⟩

theorem image_held {base : Val} (c : Invocation base) (i : Image) (j : Nat)
    (fits : j < byteLength ((family base).bytes i)) :
    (scope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) := by
  have full : j < byteLength (codeBytes i) := by
    cases i
    · exact (wrapper_prefix fits)
    all_goals exact fits
  exact .inl (.inl ⟨i, caller_region_contains_offset (codeArea base i) (c.codeValid i) j full⟩)

theorem wrapper_run {base : Val} (c : Invocation base) {ops : List Instr} {off : Nat}
    {s t : Cpu} {events : List Event} (code : CodePacket off ops)
    (present : loaded instructionBytes base s) (granted : AllowedPacket base c.authority off ops s events t) :
    LinkedReplay (family base) c.authority s events t := by
  refine run_packet code present granted ?_
  intro p i data image permissions form live observed
  obtain ⟨effect, touch, memory, _⟩ :=
    (family base).memory_effect form p p.mem data live observed (fun _ _ => rfl)
  intro j inside
  let address := base + BitVec.ofNat 64 j
  have noWrite : ¬effect.touches address := by
    intro touched
    obtain ⟨a, present, write, witness⟩ := touch address touched
    have granted := (permissions.2 a present address witness).2
    have readonly := (wrapper_rights c).separate address ((wrapper_rights c).code j inside).2
    exact readonly (by simpa [write] using granted)
  change UInt8.ofBitVec ((X86.step i p).mem.read address) = _
  rw [memory, effect.frame _ _ noWrite]
  exact image j inside

end Crypto.BlsFp2Sqrt.X86_64
