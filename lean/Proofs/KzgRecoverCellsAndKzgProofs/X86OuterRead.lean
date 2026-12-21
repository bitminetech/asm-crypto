import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterLoad

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

structure Lookup (c : Context) (s : Cpu) : Prop extends Access c .load s where
  target : canonical (c.base + 513#64) = true

theorem Tested.address (h : Tested c l v u ys i s) :
    slot s = Gap.address l v i := by
  rw [slot,h.key,h.work,Gap.address,Arena.base,BitVec.ofNat_mul]
  change _ = l.work + 8#64 + 1581056#64 + _
  bv_omega

theorem Tested.lookup (h : Tested c l v u ys i s) (a : Lookup c s) (lt : i < (absent v).size) :
    Path c s (events .load s) (found s) ∧ Head l v u ys i (found s) ∧
    RootIndex.Ready c (absent v)[i] (found s) := by
  have pc := h.pc
  rw [if_pos lt] at pc
  have path : Path c s (events .load s) (found s) := a.path pc
  obtain ⟨addr,k,m,count,zero,src⟩ := lookup_effect s h.live
  have same := h.toAt.move (fixed k) m
  have value := h.data.gaps i lt
  rw [h.address,Crypto.X86_64.byteView_read64] at src
  exact ⟨path,⟨same,by rw [m];exact h.digits⟩,
    ⟨by rw [addr,pc,BitVec.add_assoc];rfl,Blocks.keep path a.image,src.trans value,
      same.live,count,zero,a.target⟩⟩

theorem Tested.trace (h : Tested c l v u ys i s) (g : Tested c l v w ys i t)
    (_a : Lookup c s) (_b : Lookup c t) :
    events .load s = events .load t := by
  rw [events,events,lookup_trace s h.live,lookup_trace t g.live,
    h.address,g.address,h.pc,g.pc]

#print axioms Tested.address
#print axioms Tested.lookup
#print axioms Tested.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
