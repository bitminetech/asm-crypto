import Proofs.KzgEvaluate.RISCVLiteralTrace
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure LoadedLiteral (c : Context) (s t : CPU) (b : Bool) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : Stored (acc c.frame) (view s) (view t) (literalWords b).value
  running : Running c t
  pc : t.pc = c.base + BitVec.ofNat 64 (literalNext b)

theorem literal_checked (r : Running c s) (b : Bool)
    (atPC : s.pc = c.base + BitVec.ofNat 64 (literalStart b)) :
    LoadedLiteral c s (wroteLiteral b s) b (literalEvents b s) := by
  have a := r.active.ready
  have l := a.layout
  obtain ⟨mem,pc,sp,dst,poly,z,roots,fac,inv⟩ := literal_effect s b
  have data := literal_grants s b (by
    rw [r.accAddress]
    exact a.writable l.accumulator.toBlock (fun p hp => .inl (l.accInside p hp)))
  have path : c.Path s (literalEvents b s) (wroteLiteral b s) := by
    cases b
    · exact embed_main (fragment_replay (fragment _ _ _ fragments.exponentOK) atPC a.main a.exec data)
    · exact embed_main (fragment_replay (fragment _ _ _ fragments.reciprocalOK) atPC a.main a.exec data)
  have stored : Stored (acc c.frame) (view s) (view (wroteLiteral b s)) (literalWords b).value := by
    unfold view
    rw [mem,r.accAddress]
    exact BatchInverse.stored_limbs _ _ l.accumulator.valid rfl _
  have active := r.active.step path (Preserved.constant l stored)
  have regs : Registers c.entry (wroteLiteral b s) :=
    ⟨sp.trans r.regs.stack,dst.trans r.regs.dest,z.trans r.regs.point,poly.trans r.regs.poly,
      roots.trans r.regs.roots,fac.trans r.regs.factors,inv.trans r.regs.inverse⟩
  refine ⟨path,stored,⟨active,regs⟩,?_⟩
  rw [pc,atPC,BitVec.add_assoc]
  cases b <;> rfl

theorem literal_pair (r : Running c s) (g : Running d t) (same : Public c d) (b : Bool)
    (a : s.pc = c.base + BitVec.ofNat 64 (literalStart b))
    (q : t.pc = d.base + BitVec.ofNat 64 (literalStart b)) :
    ∃ u v es, LoadedLiteral c s u b es ∧ LoadedLiteral d t v b es ∧ es.length ≤ 7 := by
  have pc : s.pc = t.pc := by rw [a,q,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := r.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  obtain ⟨e,n⟩ := literal_public s t b pc sp
  exact ⟨_,_,_,literal_checked r b a,by rw [e];exact literal_checked g b q,n⟩

end Crypto.Kzg.Evaluate.RISCV64
