import Proofs.KzgBatchInverse.RISCVSeedTrace

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t b v u w : CPU} {xs : List Fr} {es fs : List (List Access)}

structure Inputs (c : Context) (xs : List Fr) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  canonical : c.req.Canonical (view c.entry)
  values : c.req.values (view c.entry) = xs

theorem Inputs.down (a : Inputs c xs) (b : Begun c s) (r : Cursor c 0 74 t)
    (store : Stored c.frame.product (view s) (view t) (encodeValue Fr.one)) :
    (engine c).Down 0 Fr.one xs t := by
  have l := a.ready.layout
  have frame : Outside c.frame.area (view c.entry) (view s) := by
    rw [b.memory];exact saved_outside c.entry l.good
  have stable := (frame.trans (store.frame.widen l.good.blocks.2.2.2.1)).stable l.apart.2
  refine ⟨r,?_,store.result⟩
  rw [← a.values]
  exact (Pending.begin a.canonical).transfer l.valid stable

theorem enter_pair (same : Public c d) (a : Inputs c xs) (z : Inputs d xs) :
    ∃ s b, ∃ es : List (List Access), c.Path c.entry es s ∧ d.Path d.entry es b ∧ es.length ≤ 32 ∧
      (engine c).Down 0 Fr.one xs s ∧ (engine d).Down 0 Fr.one xs b := by
  obtain ⟨l,h,m⟩ := a.ready.reserve a.live
  obtain ⟨r,g,n⟩ := z.ready.reserve z.live
  obtain ⟨eq,len⟩ := capture_public same a.ready z.ready a.live z.live
  obtain ⟨joint,bound⟩ := seed_public same h.ready g.ready m n
  obtain ⟨step,reg,store⟩ := h.configure m
  obtain ⟨other,reg',store'⟩ := g.configure n
  rw [← joint] at other
  rw [← eq] at r
  exact ⟨_,_,_,l.append step,r.append other,by rw [List.length_append];exact Nat.add_le_add len bound,
    a.down m reg store,z.down n reg' store'⟩

structure Answer (c : Context) (t : CPU) : Prop where
  regs : Cursor c 0 310 t
  output : c.req.outputs (view t) = reference (c.req.inputs (view c.entry))

theorem Inputs.answer (a : Inputs c xs) (f : (engine c).Finished 0 Fr.one xs s t)
    (p : Passed c 0 310 t u es) : Answer c u := by
  have result : words c.req.dest (view t) 0 xs.length = (suffix Fr.one xs).1.map encodeValue :=
    f.effect.result
  rw [← a.values,c.req.values_length] at result
  refine ⟨p.regs,?_⟩
  rw [p.mem]
  exact result.trans ((start _).symm.trans (congrArg reference a.canonical.encoded))

def bodyBound (n : Nat) := 32 + (n * (downBound + upBound) + (6 + turnBound)) + 2

theorem body_pair (same : Public c d) (a : Inputs c xs) (z : Inputs d xs) :
    ∃ s b, ∃ es : List (List Access), c.Path c.entry es s ∧ d.Path d.entry es b ∧ es.length ≤ bodyBound xs.length ∧
      Answer c s ∧ Answer d b := by
  obtain ⟨s,b,es,p,q,bound,h,g⟩ := enter_pair same a z
  have law := steps same a.ready.layout.valid z.ready.layout.valid
  obtain ⟨t,v,fs,l,r,n,left,right⟩ := law.paired h g
  have first : Cursor c 0 182 t := left.regs
  have other : Cursor d 0 182 v := right.regs
  have eq := first.back_public other same
  have u := first.back_end
  have w := other.back_end
  have k := w.path
  rw [← eq.1] at k
  refine ⟨_,_,_,(p.append l).append u.path,(q.append r).append k,?_,a.answer left u,z.answer right w⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add bound n) eq.2

end Crypto.Kzg.BatchInverse.RISCV64
