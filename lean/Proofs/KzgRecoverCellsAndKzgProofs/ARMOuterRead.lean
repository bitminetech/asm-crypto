import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterLoad

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

structure Lookup (c : Context) (s : State) : Prop extends Access c .load s where
  read : s.mem.canRead (slot s) 8 = true

theorem Tested.address (h : Tested c l v u ys i s) :
    slot s = Gap.address l v i := by
  have iter : s.readReg64 .x26 = BitVec.ofNat 64 i := h.iter
  rw [slot,h.key,iter,Gap.address,BitVec.ofNat_mul]
  bv_omega

theorem Tested.lookup (h : Tested c l v u ys i s) (a : Lookup c s) (lt : i < (absent v).size) :
    Path c s (events .load s) (found s) ∧ Head l v u ys i (found s) ∧
    RootIndex.Ready c (absent v)[i] (found s) := by
  have pc := h.pc
  rw [if_pos lt] at pc
  have path : Path c s (events .load s) (found s) := a.path pc
  obtain ⟨addr,k,m,src⟩ := lookup_effect s a.read
  have same := h.toAt.move (fixed k) m
  have value := h.data.gaps i lt
  rw [h.address] at src
  exact ⟨path,⟨same,by rw [m];exact h.digits⟩,
    ⟨by rw [addr,pc,BitVec.add_assoc];rfl,Blocks.keep path a.image,src.trans value,
      same.live⟩⟩

theorem Tested.trace (h : Tested c l v u ys i s) (g : Tested c l v w ys i t)
    (a : Lookup c s) (b : Lookup c t) (sp : (stack u).body = (stack w).body) :
    events .load s = events .load t := by
  rw [events,events,lookup_trace s a.read,lookup_trace t b.read,
    h.address,g.address,(lookup_effect s a.read).1,(lookup_effect t b.read).1,h.sp,g.sp,sp,h.pc,g.pc]

#print axioms Tested.address
#print axioms Tested.lookup
#print axioms Tested.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
