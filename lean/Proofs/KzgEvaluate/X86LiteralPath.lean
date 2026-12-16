import Proofs.KzgEvaluate.X86LiteralTrace
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure LoadedLiteral (c : Context) (s t : Cpu) (b : Bool) (es : List (Event)) : Prop where
  path : c.Path s es t
  result : Stored (acc c.frame) (view s) (view t) (literalWords b).value
  running : Running c t
  pc : t.rip = c.base + BitVec.ofNat 64 (literalNext b)

theorem literal_checked (r : Running c s) (b : Bool)
    (atPC : s.rip = c.base + BitVec.ofNat 64 (literalStart b)) :
    LoadedLiteral c s (wroteLiteral b s) b (literalEvents b s) := by
  have a := r.active.ready
  have l := a.layout
  obtain ⟨mem,pc,live,sp,dst,z,poly,roots,fac,inv⟩ := literal_effect s b r.live
  have data := literal_grants s c.auth b r.live (by
    rw [r.accAddress]
    exact a.writable l.accumulator.toBlock (fun p hp => .inl (l.accInside p hp)))
  have path : c.Path s (literalEvents b s) (wroteLiteral b s) := by
    cases b
    · exact Walk.main (fragment_replay (fragments _).exponentOK atPC a.code a.rights data live)
    · exact Walk.main (fragment_replay (fragments _).reciprocalOK atPC a.code a.rights data live)
  have stored : Stored (acc c.frame) (view s) (view (wroteLiteral b s)) (literalWords b).value := by
    unfold view
    rw [mem,r.accAddress]
    exact BatchInverse.stored_limbs _ _ l.accumulator.valid rfl _
  have active := r.active.step path (Preserved.constant l stored)
  have regs : Registers c.entry (wroteLiteral b s) :=
    ⟨sp.trans r.regs.stack,dst.trans r.regs.dest,z.trans r.regs.point,poly.trans r.regs.poly,
      roots.trans r.regs.roots,fac.trans r.regs.factors,inv.trans r.regs.inverse⟩
  refine ⟨path,stored,⟨active,regs,live,r.mulCode,r.target,r.resume⟩,?_⟩
  rw [pc,atPC,BitVec.add_assoc]
  cases b <;> rfl

theorem literal_pair (r : Running c s) (g : Running d t) (same : Public c d) (b : Bool)
    (a : s.rip = c.base + BitVec.ofNat 64 (literalStart b))
    (q : t.rip = d.base + BitVec.ofNat 64 (literalStart b)) :
    ∃ u v es, LoadedLiteral c s u b es ∧ LoadedLiteral d t v b es ∧ es.length ≤ 7 := by
  have pc : s.rip = t.rip := by rw [a,q,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := r.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  obtain ⟨e,n⟩ := literal_public s t b r.live g.live pc sp
  exact ⟨_,_,_,literal_checked r b a,by rw [e];exact literal_checked g b q,n⟩

end Crypto.Kzg.Evaluate.X86_64
