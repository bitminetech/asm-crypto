import Proofs.BlsFp2Sqrt.RISCVScalarWrapper

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

def halfSum (s : CPU) : Fp := (inputFp s 0 + normRoot s) * (Fp.ofNat 2).inverse

structure Midpoint {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+148#64
  context : Context c s
  pointers : Pointers c s
  tag : s.reg 19 = normTag c.cpu
  input : BodyMemory c s
  value : workspace c.cpu s 1 = fromFp (halfSum c.cpu)

private theorem half_literal {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (halfArea base).base).value = fromFp ((Fp.ofNat 2).inverse) := by
  have unchanged : ReadSame s.mem c.cpu.mem (halfArea base) :=
    fun p h => ctx.constants p (.inr (.inl h))
  rw [unchanged.limbs c.half.extent (by change 48 ≤ 48; decide)]
  exact c.halfValue

theorem midpoint_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : NormReady c s) (b : NormReady d t) :
    ∃ x y events, events.length ≤ 4000 ∧ Native c s events x ∧ Native d t events y ∧ Midpoint c x ∧ Midpoint d y := by
  have realS : scalarLeft c 5 s = fromFp (inputFp c.cpu 0) := input_at a.input 0
  have realT : scalarLeft d 5 t = fromFp (inputFp d.cpu 0) := input_at b.input 0
  have rootS : scalarRight c 5 s = fromFp (normRoot c.cpu) := a.root
  have rootT : scalarRight d 5 t = fromFp (normRoot d.cpu) := b.root
  obtain ⟨s1, t1, first, countA, p1, q1, u, v⟩ :=
    addition_wrapper pub rfl a.ready b.ready (reduced realS) (reduced rootS) (reduced realT) (reduced rootT)
  have unnormalized {k : Invocation base} {r out : CPU}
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
  obtain ⟨s2, t2, second, countB, p2, q2, f, g⟩ :=
    multiply_wrapper pub rfl a6 b6 (reduced hs) (reduced ht)
  have finish {k : Invocation base} {r x out : CPU} (before : NormReady k r)
      (sum : ScalarUpdated k 5 r x ((scalarLeft k 5 r + scalarRight k 5 r) % modulus))
      (times : ScalarUpdated k 6 x out (BlsFpMul.referenceValue (scalarLeft k 6 x) (scalarRight k 6 x))) :
      Midpoint k out := by
    have left := unnormalized before sum
    have right : scalarRight k 6 x = fromFp ((Fp.ofNat 2).inverse) := half_literal sum.context
    have stored : workspace k.cpu out 1 = _ := times.result
    rw [left, right, mul_value] at stored
    exact ⟨times.pc, times.context, times.pointers, (times.kept 19 (by decide)).trans
      ((sum.kept 19 (by decide)).trans before.tag), times.input (sum.input before.input), stored⟩
  refine ⟨s2, t2, _, ?_, .append p1 p2, .append q1 q2, finish a u f, finish b v g⟩
  rw [List.length_append, countA, countB]
  decide +kernel

end Crypto.BlsFp2Sqrt.RISCV64
