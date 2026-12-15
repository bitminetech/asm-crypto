import Proofs.Secp256k1Decompress.X86Public

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)


attribute [local irreducible] LiftX.lift inputBytes liftedEntry affineEntry serialized
theorem paired {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t) :
    ∃ u v events, LinkedReplay (family base) a s events u ∧ LinkedReplay (family base) b t events v := by

  obtain ⟨u,p,liftA,obsA,x⟩ := left.run_lift
  obtain ⟨v,q,liftB,obsB,y⟩ := right.run_lift
  obtain ⟨testA,d⟩ := left.test_lift liftA x
  obtain ⟨testB,e⟩ := right.test_lift liftB y
  have frontA := liftA.append testA
  have frontB := liftB.append testB
  rw [lift_public left right same,lift_run_public left right same obsA obsB,gate_public same x y] at frontA
  cases ok : LiftX.lift (inputBytes s) with
  | none =>
    have r := left.rejected d ok
    have z := right.rejected e (by rw [← same.bytes,ok])
    have path := frontA.append (left.exit_path frontA r).1
    have last := leave_public left right same frontA frontB r z
    rw [last] at path
    exact ⟨_,_,_,path,frontB.append (right.exit_path frontB z).1⟩
  | some point =>
    have yes : LiftX.lift (inputBytes t) = some point := by rw [← same.bytes,ok]
    have callA := left.affine_invocation frontA d ok
    have callB := right.affine_invocation frontB e yes
    have entry := affine_same same (left.affine_ready d ok).1 (right.affine_ready e yes).1
    obtain ⟨a,b,tr,runA,runB,m,n⟩ := callA.execute_pair callB entry
    have midA := (frontA.append (left.affine_path frontA d ok)).append (embed_affine runA)
    have midB := (frontB.append (right.affine_path frontB e yes)).append (embed_affine runB)
    have prior := left.converted d ok callA m
    have next := right.converted e yes callB n
    obtain ⟨writeA,r⟩ := left.write_output midA ok prior
    obtain ⟨writeB,z⟩ := right.write_output midB yes next
    have endA := midA.append writeA
    have endB := midB.append writeB
    have path := endA.append (left.exit_path endA r).1
    have last := leave_public left right same endA endB r z
    rw [edge_public same d e ok yes,serialize_public left right same midA midB prior next,last] at path
    exact ⟨_,_,_,path,endB.append (right.exit_path endB z).1⟩

end Crypto.Secp256k1.Decompress.X86_64
