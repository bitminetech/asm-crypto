import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterCount

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)


theorem StateAt.store (h : StateAt l v u ys s) (k : Same s t) (d : Address)
    (data : t.mem = s.mem.write64 (s.reg 2) d) :
    StateAt l v u ys t ∧ ∀ a, Unchanged s.mem t.mem (area l v a) := by
  have room := h.data.table.room
  have fit := room.space.room
  have part := Entrance.split fit
  have lim : 0 + 8 ≤ (Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.locals (stack u) 16).bytes :=
    by change _ ≤ 16;omega
  have sub := regionSlice_inside _ _ _ part.localValid lim
  have val := regionSlice_valid _ _ _ part.localValid lim
  simp [Crypto.HMACSHA256.regionSlice] at sub val
  have stackOnly : Layout.StackOnly (stack u) s.mem t.mem := by
    intro q off
    rw [data,h.sp]
    exact Crypto.BlsPairingCheck.outside_store _ _ val q (fun z => off (part.localIn q (sub q z)))
  have saved : Rows.Kept u s t := by
    unfold Rows.Kept
    rw [data,h.sp]
    exact fun q hit => Crypto.BlsPairingCheck.outside_store _ _ val q
      (fun z => part.disjoint q ⟨sub q z,hit⟩)
  exact ⟨⟨h.data.stack stackOnly,h.slots.keep fit saved,k.regs.trans h.regs,trivial⟩,
    fun a q hit => stackOnly q (fun z => room.space.scratch q
      ⟨z,(Arena.usable room.space.valid room.ready a).inside q hit⟩)⟩

#print axioms StateAt.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
