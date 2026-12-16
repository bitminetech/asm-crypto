import Proofs.KzgEvaluate.ARMLiteralTrace
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure LoadedLiteral (c : Context) (s t : State) (b : Bool) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  result : Stored (acc c.frame) (view s) (view t) (literalWords b).value
  running : Running c t
  pc : t.pc = c.base + BitVec.ofNat 64 (literalNext b)

theorem literal_checked (r : Running c s) (b : Bool)
    (atPC : s.pc = c.base + BitVec.ofNat 64 (literalStart b)) :
    LoadedLiteral c s (wroteLiteral b s) b (literalEvents b s) := by
  have a := r.active.ready
  have l := a.layout
  obtain ⟨mem,pc,alive,sp,dst,poly,z,roots,fac,inv⟩ := literal_effect s b r.localAligned r.localWrite
  have live := alive.trans r.live
  have path : c.Path s (literalEvents b s) (wroteLiteral b s) := by
    cases b
    · exact segment fragments.exponentOK atPC a.code live
    · exact segment fragments.reciprocalOK atPC a.code live
  have stored : Stored (acc c.frame) (view s) (view (wroteLiteral b s)) (literalWords b).value := by
    unfold view
    rw [mem,r.accAddress]
    exact BatchInverse.stored_limbs _ _ l.accumulator.valid rfl _
  have active := r.active.step path (Preserved.constant l stored)
  have regs : Registers c.entry (wroteLiteral b s) :=
    ⟨sp.trans r.regs.stack,dst.trans r.regs.dest,z.trans r.regs.point,poly.trans r.regs.poly,
      roots.trans r.regs.roots,fac.trans r.regs.factors,inv.trans r.regs.inverse⟩
  refine ⟨path,stored,⟨active,regs,live,r.mulCode⟩,?_⟩
  rw [pc,atPC,BitVec.add_assoc]
  cases b <;> rfl

theorem literal_pair (r : Running c s) (g : Running d t) (same : Public c d) (b : Bool)
    (a : s.pc = c.base + BitVec.ofNat 64 (literalStart b))
    (q : t.pc = d.base + BitVec.ofNat 64 (literalStart b)) :
    ∃ u v es, LoadedLiteral c s u b es ∧ LoadedLiteral d t v b es ∧ es.length ≤ 7 := by
  have pc : s.pc = t.pc := by rw [a,q,same.base]
  have sp : s.sp = t.sp := r.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  obtain ⟨e,n⟩ := literal_public r g b pc sp
  exact ⟨_,_,_,literal_checked r b a,by rw [e];exact literal_checked g b q,n⟩

end Crypto.Kzg.Evaluate.ARM64
