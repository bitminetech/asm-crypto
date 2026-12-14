import Proofs.BlsFp2Sqrt.X86Latch

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

def halfSum (s : Cpu) : Fp := (inputFp s 0 + normRoot s) * (Fp.ofNat 2).inverse

structure Midpoint {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base+206#64
  live : s.ms = none
  context : Context c s
  pointers : Pointers c s
  tag : Value.trunc .b (s.regs.get .r12) = normTag c.cpu
  input : BodyMemory c s
  value : workspace c.cpu s 1 = fromFp (halfSum c.cpu)

private theorem half_literal {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    (readLimbs s.mem (halfArea base).base).value = fromFp ((Fp.ofNat 2).inverse) := by
  have equal := limbs_kept c.cpu.mem s.mem (halfArea base) c.half.extent (by change 48 ≤ 48; decide)
    (fun p h => ctx.constants p (.inr (.inl h)))
  rw [equal]
  exact c.halfValue

theorem midpoint_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : NormReady c s) (b : NormReady d t) :
    ∃ x y events, events.length ≤ 4000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧ Midpoint c x ∧ Midpoint d y := by
  have realS : scalarLeft c 5 s = fromFp (inputFp c.cpu 0) := input_at a.input 0
  have realT : scalarLeft d 5 t = fromFp (inputFp d.cpu 0) := input_at b.input 0
  have rootS : scalarRight c 5 s = fromFp (normRoot c.cpu) := a.root
  have rootT : scalarRight d 5 t = fromFp (normRoot d.cpu) := b.root
  obtain ⟨s1, t1, first, count1, p1, q1, u, v⟩ :=
    addition_wrapper pub rfl a.ready b.ready (reduced realS) (reduced rootS) (reduced realT) (reduced rootT)
  have unnormalized {k : Invocation base} {r out : Cpu}
      (before : NormReady k r) (sum : ScalarUpdated k 5 r out ((scalarLeft k 5 r + scalarRight k 5 r) % modulus)) :
      scalarLeft k 6 out = fromFp (inputFp k.cpu 0 + normRoot k.cpu) := by
    have written : scalarLeft k 6 out = _ := sum.result
    have left : scalarLeft k 5 r = fromFp (inputFp k.cpu 0) := input_at before.input 0
    have right : scalarRight k 5 r = fromFp (normRoot k.cpu) := before.root
    rw [written, left, right, add_value]
  have a6 : AtCall c 6 s1 := u.next rfl
  have b6 : AtCall d 6 t1 := v.next rfl
  have hs : scalarRight c 6 s1 = fromFp ((Fp.ofNat 2).inverse) := half_literal u.context
  have ht : scalarRight d 6 t1 = fromFp ((Fp.ofNat 2).inverse) := half_literal v.context
  obtain ⟨s2, t2, second, count2, p2, q2, f, g⟩ :=
    multiply_wrapper pub rfl a6 b6 (reduced hs) (reduced ht)
  have finish {k : Invocation base} {r x out : Cpu} (before : NormReady k r)
      (sum : ScalarUpdated k 5 r x ((scalarLeft k 5 r + scalarRight k 5 r) % modulus))
      (times : ScalarUpdated k 6 x out (BlsFpMul.referenceValue (scalarLeft k 6 x) (scalarRight k 6 x))) :
      Midpoint k out := by
    have left := unnormalized before sum
    have right : scalarRight k 6 x = fromFp ((Fp.ofNat 2).inverse) := half_literal sum.context
    have stored : workspace k.cpu out 1 = _ := times.result
    rw [left, right, mul_value] at stored
    exact ⟨times.pc, times.live, times.context, times.pointers,
      (congrArg (Value.trunc .b) (times.firstFlag.trans sum.firstFlag)).trans before.tag,
      times.input (sum.input before.input), stored⟩
  have small : (first++second).length ≤ 4000 := by
    rw [List.length_append]
    omega
  exact ⟨s2, t2, _, small, p1.append p2, q1.append q2, finish a u f, finish b v g⟩

end Crypto.BlsFp2Sqrt.X86_64
