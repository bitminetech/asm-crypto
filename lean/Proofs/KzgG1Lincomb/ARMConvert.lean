import Proofs.KzgG1Lincomb.ARMScan
import Proofs.KzgG1Lincomb.ARMReturn
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMLatch
import Proofs.KzgG1Lincomb.ARMEnter
import Proofs.KzgG1Lincomb.ARMRead


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.G1Fft (scalar_result)
variable (permit : w.Permission) (svc : a.Callees)
include permit svc

theorem convert (hi : i < w.req.n) (h : ∀ b, w.At b (S b) (.convert i)) :
    a.model.Stay S (if i+1 < w.req.n then .convert (i+1) else .scan 31 0) := by
  let c : Cursor := ⟨0,i,0⟩
  obtain ⟨T,p,t⟩ := a.doConvertArgs z (S := S) (fun b => (h b).toHere)
  have params (b : Bool) : Params w.req w.frame c .canonical (T b) := by
    have cur : (S b).readReg64 .x24 = word i := (h b).mark.1
    have src : (S b).readReg64 .x27 = w.req.scalars := (h b).mark.2
    refine ⟨?_,?_,fun e => False.elim (e rfl)⟩
    · rw [(t b).first,src,cur,cursor_shift];rfl
    · rw [(t b).second,(h b).buf,cur,cursor_shift]
      exact (converted_base _ _).symm
  have scalar (b : Bool) := (t b).active.intact.scalar w.layout.toLayout hi
  have input (b : Bool) : ChildInputs w.req w.frame c (view (T b)) .canonical := by
    change residue (view (T b)) (slot w.req.table i).base < Crypto.Kzg.FrSub.modulus
    rw [scalar]
    exact (w.inputs b).scalars i hi
  obtain ⟨U,q,u⟩ := a.call z permit svc (S := T) (c := c) .canonical hi
    (fun b => (t b).toHere) params input
  have val (b : Bool) : residue (view (U b)) (w.req.converted i).base = w.vector[i].val := by
    have e : residue (view (U b)) (w.req.converted i).base =
        (Crypto.Kzg.FrInverse.decodeValue (residue (view (T b)) (slot w.req.table i).base)).val :=
      scalar_result (u b).value
    rw [e,scalar,← z.same b,Request.xs,Crypto.Kzg.Fft.values,Vector.getElem_ofFn]
    rfl
  have same : w.Stable S U := (Quiet.stable (fun b => (t b).toQuiet)).trans
    (fun _ hj b _ v => w.layout.keep_canonical hj hi (u b).frame v)
  have next (b : Bool) : Converted w.req w.vector (view (U b)) (i+1) :=
    ((t b).preserves (h b).converted).next w.layout hi (u b).frame (val b)
  have le := SessionLimit w
  have step (b : Bool) : (U b).readReg64 .x24 + 1#64 = word (i+1) :=
    (congrArg (· + 1#64) ((u b).cur.trans ((t b).cursor.trans (h b).mark.1))).trans (cursor_inc (by omega))
  have lt : word (i+1) < word w.req.n ↔ i+1 < w.req.n := word_lt (by omega) le
  split
  · rename_i more
    obtain ⟨V,r,v⟩ := a.doConvertNext z (S := U) (off := 116)
      (fun b => (u b).toHere) (by
        intro b;rw [step,(u b).count,if_pos (lt.mpr more),BitVec.add_assoc];rfl)
    refine ⟨V,((p.join q).join r).route (by omega),?_,same.trans (Quiet.stable (fun b => (v b).toQuiet))⟩
    intro b
    exact ⟨(v b).toHere,⟨(v b).cursor.trans (step b),(v b).scalars.trans
      ((u b).factor.trans ((t b).scalars.trans (h b).mark.2))⟩,(v b).preserves (next b)⟩
  · rename_i last
    obtain ⟨V,r,v⟩ := a.doConvertNext z (S := U) (off := 140)
      (fun b => (u b).toHere) (by
        intro b;rw [step,(u b).count,if_neg (mt lt.mp last),BitVec.add_assoc];rfl)
    obtain ⟨W,e,g⟩ := a.doScanStart z (S := V) (fun b => (v b).toHere)
    obtain ⟨X,f,x⟩ := a.doScanWindow z (S := W) (fun b => (g b).toHere)
    refine ⟨X,((((p.join q).join r).join e).join f).route (by omega),?_,
      ((same.trans (Quiet.stable (fun b => (v b).toQuiet))).trans (Quiet.stable (fun b => (g b).toQuiet))).trans (Quiet.stable (fun b => (x b).toQuiet))⟩
    intro b
    have full := next b
    rw [show i+1 = w.req.n by omega] at full
    refine ⟨(x b).toHere,⟨(x b).cursor,?_,?_⟩,
      (x b).preserves ((g b).preserves ((v b).preserves full))⟩
    · rw [(x b).win,(g b).win] <;> rfl
    · rw [running,(x b).scalars,(g b).scalars,(v b).temp]

theorem prepare : a.model.Prepare :=
  ⟨fun h => a.init z h,fun hi h => a.convert z permit svc hi h,
    fun i hk h => a.scan z i hk h⟩

#print axioms prepare

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
