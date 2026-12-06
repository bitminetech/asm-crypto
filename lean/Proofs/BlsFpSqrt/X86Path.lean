import Proofs.BlsFpSqrt.X86Result

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

theorem square_scope_parent {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s) (x : Val)
    (inside : (Crypto.BlsFpMul.X86_64.callScope (multiplyAt base) (squareEntry base s)).protected x) :
    (scope base c.cpu).protected x := by
  rcases inside with shared | write
  · rcases shared with code | pool | link | source
    · exact .inl (.inl ⟨.multiply, code⟩)
    · exact .inl (.inr (.inr (.inr (.inl pool))))
    · exact .inr (.inl (inner_in_frame c (square_slot p ▸ link)))
    · have region (x : Val) (hit : (candidateArea c.cpu).Contains x) :=
        regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) x hit
      rcases source.1 with left | right
      · exact .inr (.inl (region x ((square_entry p).left ▸ left)))
      · exact .inr (.inl (region x ((square_entry p).right ▸ right)))
  · exact .inr (.inl (square_child_exclusive p x write))

theorem square_authority_parent {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s) :
    ScopedAuthority (scope base c.cpu) (squareAuthority c s) :=
  ⟨fun x h => square_scope_parent p x h.2, fun x h => .inl (square_child_exclusive p x h.2),
   fun x h => square_scope_parent p x h.2⟩

theorem image_after_power {base : Val} (c : Invocation base) {s : Cpu} {events : List Event}
    (power : Crypto.BlsFpPow.X86_64.Native (powerAt base) (powerAuthority c) (powerEntry base c.cpu) events s)
    (before : ∀ i, loaded (instructions i) (imageBase base i) (powerEntry base c.cpu)) (i : Image) :
    loaded (instructions i) (imageBase base i) s := by
  intro j fits
  let p := imageBase base i + BitVec.ofNat 64 j
  have denied : ¬c.authority.writable p := (c.codeRights i).separate p ((c.codeRights i).code j fits).2
  exact (congrArg UInt8.ofBitVec (power.keeps_unwritable p
    (fun touches => denied touches.1))).trans (before i j fits)

theorem image_after_square {base : Val} (c : Invocation base) {s t : Cpu} {events : List Event}
    (square : Crypto.BlsFpMul.X86_64.Replay (multiplyAt base) (squareAuthority c s) (squareEntry base s)
      Crypto.BlsFpMul.X86_64.code events t)
    (before : loaded x86Instructions base (squareEntry base s)) : loaded x86Instructions base t := by
  intro j fits
  have cap := (c.codeRights .sqrt).code j fits
  have no : ¬(squareAuthority c s).writable (base + BitVec.ofNat 64 j) :=
    fun h => (c.codeRights .sqrt).separate _ cap.2 h.1
  exact (congrArg UInt8.ofBitVec (product_keeps_unwritable square _ no)).trans (before j fits)

structure AfterPower {base : Val} (c : Invocation base) (s : Cpu) (events : List Event) : Prop where
  path : Native c c.cpu events s
  value : Powered c s
  code : ∀ i, loaded (instructions i) (imageBase base i) s

theorem power_stage {base : Val} (c : Invocation base) : ∃ s events, AfterPower c s events := by
  obtain ⟨first, wrapper⟩ := power_prelude c
  obtain ⟨s, powerEvents, pow, value⟩ := power_serial c wrapper
  have images (i : Image) := wrapper.keeps_code (c.codeRights i) (c.loaded i)
  refine ⟨s, first ++ (powerEvents ++ []), ⟨.wrapper wrapper (.power pow (.done s)), value, ?_⟩⟩
  exact image_after_power c pow images

theorem after_power {base : Val} (c : Invocation base) {s : Cpu} {front : List Event}
    (known : AfterPower c s front) :
    ∃ t events, Native c s events t ∧ SerialResult c t := by
  obtain ⟨setup, first⟩ := square_setup_replay known.value (known.code .sqrt)
  obtain ⟨squareState, squareEvents, square, value⟩ := square_serial known.value
    (first.keeps_code (c.codeRights .multiply) (known.code .multiply))
  have sqrtCode := image_after_square c square (first.keeps_code (c.codeRights .sqrt) (known.code .sqrt))
  obtain ⟨check, decision, decided⟩ := decision_replay value sqrtCode
  have tail := ready_tail value decided
  obtain ⟨finish, retired⟩ := tail_replay tail (decision.keeps_code (c.codeRights .sqrt) sqrtCode)
  refine ⟨_, setup ++ (squareEvents ++ ((check ++ finish) ++ [])), ?_, serial_result tail⟩
  exact .wrapper first (.product (square_authority_parent known.value) (fun x h => square_child_exclusive known.value x h.2) square (.wrapper (decision.append retired) (.done _)))

theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, Native c c.cpu events out ∧ SerialResult c out := by
  obtain ⟨s, before, power⟩ := power_stage c
  obtain ⟨out, after, finish, value⟩ := after_power c power
  exact ⟨out, before ++ after, power.path.append finish, value⟩

end Crypto.BlsFpSqrt.X86_64
