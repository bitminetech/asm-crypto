import Proofs.BlsFpSqrt.X86Path
import Proofs.BlsFpSqrt.X86PublicEntry

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.BlsFpPow.X86_64 (observation_count)

theorem prelude_exact {base : Val} (c : Invocation base) :
    WrapperReplay base c.authority c.cpu
      (publicEvents entry c.cpu ++ [callEvents 0 (entered c.cpu)]) (powerEntry base c.cpu) := by
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready := prepare c.cpu c.active
  have site : (entered c.cpu).rip = callAddress base 0 := by rw [ready.pc, c.pc]; rfl
  have first := replay_fragment_events spans_checked.1 start (c.loaded .sqrt) (c.codeRights .sqrt) (entry_grants c) ready.live
  exact first.append (call_replay c 0 site ready.live c.canonicalPower
    (first.keeps_code (c.codeRights .sqrt) (c.loaded .sqrt)) ready.stack)

theorem front_public {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    publicEvents entry c.cpu ++ [callEvents 0 (entered c.cpu)] =
      publicEvents entry d.cpu ++ [callEvents 0 (entered d.cpu)] := by
  have a := prepare c.cpu c.active
  have b := prepare d.cpu d.active
  have pc := a.pc.trans ((congrArg (· + 31#64) (c.pc.trans d.pc.symm)).trans b.pc.symm)
  have stack := a.stack.trans ((congrArg (· - 152#64) same.stack).trans b.stack.symm)
  rw [entry_public same, call_public 0 pc stack]

theorem powers_paired {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    ∃ s t events, events.length ≤ 306000 ∧ AfterPower c s events ∧ AfterPower d t events := by
  let first := publicEvents entry c.cpu ++ [callEvents 0 (entered c.cpu)]
  have left : WrapperReplay base c.authority c.cpu first (powerEntry base c.cpu) := prelude_exact c
  have right : WrapperReplay base d.authority d.cpu first (powerEntry base d.cpu) := by
    unfold first
    rw [front_public same]
    exact prelude_exact d
  obtain ⟨s, t, rest, count, powS, powT, valueS, valueT⟩ :=
    Crypto.BlsFpPow.X86_64.paired (child_public same left right)
  have heldS (i : Image) := left.keeps_code (c.codeRights i) (c.loaded i)
  have heldT (i : Image) := right.keeps_code (d.codeRights i) (d.loaded i)
  refine ⟨s, t, first ++ (rest ++ []), ?_,
    ⟨.wrapper left (.power powS (.done s)), powered_value c left powS valueS, image_after_power c powS heldS⟩,
    ⟨.wrapper right (.power powT (.done t)), powered_value d right powT valueT, image_after_power d powT heldT⟩⟩
  have firstCount : first.length = 12 := by
    unfold first
    rw [List.length_append, observation_count]
    change entry.length + 1 = 12
    decide +kernel
  simp only [List.length_append, firstCount, List.length_nil, Nat.add_zero,
    Crypto.BlsFpPow.X86_64.instructionBound] at *
  omega

theorem square_exact {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base s) :
    WrapperReplay base c.authority s
      (publicEvents squareSetup s ++ [callEvents 1 (execute squareSetup s)]) (squareEntry base s) := by
  have data : DataGrants c.authority squareSetup s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have site : s.rip = base + BitVec.ofNat 64 36 := p.pc
  have a := square_args s p.live
  have front := replay_fragment_events spans_checked.2.1 site code (c.codeRights .sqrt) data a.live
  have atCall : (execute squareSetup s).rip = callAddress base 1 := by
    rw [a.pc, p.pc, BitVec.add_assoc]
    rfl
  have stack : (execute squareSetup s).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 :=
    (a.kept .rsp (by decide) (by decide) (by decide)).trans p.stack
  exact front.append (call_replay c 1 atCall a.live c.canonicalMultiply
    (front.keeps_code (c.codeRights .sqrt) code) stack)

theorem square_setup_public {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : SamePublic c d) (p : Powered c s) (q : Powered d t) :
    publicEvents squareSetup s ++ [callEvents 1 (execute squareSetup s)] =
      publicEvents squareSetup t ++ [callEvents 1 (execute squareSetup t)] := by
  have a := square_args s p.live
  have b := square_args t q.live
  have head : publicEvents squareSetup s = publicEvents squareSetup t := by
    apply pure_observe _ _ (p.pc.trans q.pc.symm) a.live b.live
    · intro i found u
      simp only [squareSetup, List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl <;> rfl
    · decide +kernel
  have pc : (execute squareSetup s).rip = (execute squareSetup t).rip := by rw [a.pc, b.pc, p.pc, q.pc]
  have stack : (execute squareSetup s).regs.get .rsp = (execute squareSetup t).regs.get .rsp := by
    rw [a.kept .rsp (by decide) (by decide) (by decide), b.kept .rsp (by decide) (by decide) (by decide),
      p.stack, q.stack, same.stack]
  rw [head, call_public 1 pc stack]

theorem square_child_public {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : SamePublic c d) (p : Powered c s) (q : Powered d t) :
    Crypto.BlsFpMul.X86_64.PublicPointers (squareEntry base s) (squareEntry base t) := by
  have left := square_entry p
  have right := square_entry q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left.stack, right.stack, same.stack]
  · exact left.output.trans ((show (squareArea c.cpu).base = (squareArea d.cpu).base by
      simp only [square_address, same.stack]).trans right.output.symm)
  · change (Crypto.BlsFpMul.X86_64.leftRegion (squareEntry base s)).base =
      (Crypto.BlsFpMul.X86_64.leftRegion (squareEntry base t)).base
    rw [left.left, right.left, candidate_address, candidate_address, same.stack]
  · change (Crypto.BlsFpMul.X86_64.rightRegion (squareEntry base s)).base =
      (Crypto.BlsFpMul.X86_64.rightRegion (squareEntry base t)).base
    rw [left.right, right.right, candidate_address, candidate_address, same.stack]

end Crypto.BlsFpSqrt.X86_64
