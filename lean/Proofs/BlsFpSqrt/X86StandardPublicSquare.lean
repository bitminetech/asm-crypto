import Proofs.BlsFpSqrt.X86StandardPublicPower
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

structure AfterSquare {fast : Bool} {base : Val} {c : Invocation fast base} (s out : Cpu) (events : List Event) : Prop where
  path : Native c s events out
  value : Squared c out

theorem square_exact {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    WrapperReplay fast base c.authority s
      (publicEvents squareArguments s ++ [callEvents fast 1 (execute squareArguments s)]) (squareEntry fast base s) := by
  have data : DataGrants c.authority squareArguments s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have a := square_prepare s p.live
  have front := replay_fragment_events (spans_checked fast).2.1 p.pc (powered_image p) (c.codeRights .sqrt) data a.live
  have atCall : (execute squareArguments s).rip = callAddress base 1 := by rw [a.pc, p.pc, BitVec.add_assoc]; rfl
  exact front.append (call_replay c 1 atCall a.live c.canonicalMultiply
    (front.keeps_code (c.codeRights .sqrt) (powered_image p)) (a.stack.trans p.stack))

theorem square_setup_public {fast : Bool} {base : Val} {c d : Invocation fast base} {s t : Cpu}
    (same : SamePublic c d) (p : Powered c s) (q : Powered d t) :
    publicEvents squareArguments s ++ [callEvents fast 1 (execute squareArguments s)] =
      publicEvents squareArguments t ++ [callEvents fast 1 (execute squareArguments t)] := by
  have a := square_prepare s p.live
  have b := square_prepare t q.live
  have head : publicEvents squareArguments s = publicEvents squareArguments t := by
    apply pure_observe _ _ (p.pc.trans q.pc.symm) a.live b.live
    · intro i found u
      simp only [squareArguments, List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl <;> rfl
    · decide +kernel
  have pc : (execute squareArguments s).rip = (execute squareArguments t).rip := by rw [a.pc, b.pc, p.pc, q.pc]
  have stack : (execute squareArguments s).regs.get .rsp = (execute squareArguments t).regs.get .rsp := by
    rw [a.stack, b.stack, p.stack, q.stack, same.stack]
  rw [head, call_public fast 1 pc stack]

theorem square_child_public {base : Val} {c d : Invocation false base} {s t : Cpu}
    (same : SamePublic c d) (p : Powered c s) (q : Powered d t) :
    Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (squareEntry false base s) (squareEntry false base t) := by
  have left := square_entry p
  have right := square_entry q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left.stack, right.stack, same.stack]
  · rw [left.output, right.output, square_address, square_address, same.stack]
  · rw [left.left, right.left, candidate_address, candidate_address, same.stack]
  · rw [left.right, right.right, candidate_address, candidate_address, same.stack]

theorem square_adx_child_public {base : Val} {c d : Invocation true base} {s t : Cpu}
    (same : SamePublic c d) (p : Powered c s) (q : Powered d t) :
    Crypto.BlsFpMul.X86_64.ADX.PublicPointers (squareEntry true base s) (squareEntry true base t) := by
  have left := square_entry p
  have right := square_entry q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left.stack, right.stack, same.stack]
  · rw [left.output, right.output, square_address, square_address, same.stack]
  · rw [left.left, right.left, candidate_address, candidate_address, same.stack]
  · rw [left.right, right.right, candidate_address, candidate_address, same.stack]

theorem product_count {base : Val} {auth : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (replay : Crypto.BlsFpMul.X86_64.StandardCall.Replay base auth s ops events t) : events.length = ops.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem product_adx_count {base : Val} {auth : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (replay : Crypto.BlsFpMul.X86_64.ADX.Replay base auth s ops events t) : events.length = ops.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem squares_paired {fast : Bool} {base : Val} {c d : Invocation fast base} {s t : Cpu} {before : List Event}
    (same : SamePublic c d) (left : AfterPower c s before) (right : AfterPower d t before) :
    ∃ x y events, events.length ≤ 10000 ∧ AfterSquare (c := c) s x events ∧ AfterSquare (c := d) t y events := by
  let first := publicEvents squareArguments s ++ [callEvents fast 1 (execute squareArguments s)]
  have firstS : WrapperReplay fast base c.authority s first (squareEntry fast base s) := square_exact left.value
  have firstT : WrapperReplay fast base d.authority t first (squareEntry fast base t) := by
    unfold first
    rw [square_setup_public same left.value right.value]
    exact square_exact right.value
  cases fast with
  | false =>
    have codeS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image left.value
    have codeT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base t) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image right.value
    obtain ⟨x, eventsS, _, productS, resultS⟩ := square_run left.value
    obtain ⟨y, eventsT, _, productT, resultT⟩ := square_run right.value
    have shared := Crypto.BlsFpMul.X86_64.StandardCall.public_trace
      (squareInvocation left.value codeS).inputs (squareInvocation right.value codeT).inputs
      (square_child_public same left.value right.value)
    have sameEvents := productS.observes.trans (shared.trans productT.observes.symm)
    have count : (first ++ (eventsS ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_count productS]
      decide +kernel
    refine ⟨x, y, first ++ (eventsS ++ []), count, ⟨?_, square_done left.value codeS resultS⟩,
      ⟨?_, square_done right.value codeT resultT⟩⟩
    · exact .wrapper firstS (.baseline rfl (square_authority_parent left.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) productS (.done x))
    · rw [sameEvents]
      exact .wrapper firstT (.baseline rfl (square_authority_parent right.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) productT (.done y))
  | true =>
    have codeS : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image left.value
    have codeT : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base t) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image right.value
    obtain ⟨x, eventsS, _, productS, resultS⟩ := square_adx_run left.value
    obtain ⟨y, eventsT, _, productT, resultT⟩ := square_adx_run right.value
    have shared := Crypto.BlsFpMul.X86_64.ADX.public_trace
      (squareADXInvocation left.value codeS).inputs (squareADXInvocation right.value codeT).inputs
      (square_adx_child_public same left.value right.value)
    have sameEvents := productS.observes.trans (shared.trans productT.observes.symm)
    have count : (first ++ (eventsS ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_adx_count productS]
      decide +kernel
    refine ⟨x, y, first ++ (eventsS ++ []), count, ⟨?_, square_adx_done left.value codeS resultS⟩,
      ⟨?_, square_adx_done right.value codeT resultT⟩⟩
    · exact .wrapper firstS (.accelerated rfl (square_adx_authority_parent left.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) productS (.done x))
    · rw [sameEvents]
      exact .wrapper firstT (.accelerated rfl (square_adx_authority_parent right.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) productT (.done y))

end Crypto.BlsFpSqrt.X86_64.Standard
