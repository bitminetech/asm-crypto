import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterCount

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


open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView_write64)

theorem StateAt.store (h : StateAt l v u ys s) (k : Same s t) (n : Nat) (le : n ≤ 24) (d : Address)
    (data : t.mem = s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 n) d) :
    StateAt l v u ys t ∧ ∀ a, Unchanged (byteView s.mem) (byteView t.mem) (area l v a) := by
  have room := h.data.table.room
  have fit := room.space.room
  have part := Entrance.split fit
  have lim : n + 8 ≤ (Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.locals (stack u) 40).bytes :=
    by change _ ≤ 40;omega
  have sub := regionSlice_inside _ _ _ part.localValid lim
  have val := regionSlice_valid _ _ _ part.localValid lim

  have stackOnly : Layout.StackOnly (stack u) (byteView s.mem) (byteView t.mem) := by
    intro q off
    rw [data,byteView_write64,h.sp]
    exact Crypto.BlsPairingCheck.outside_store _ _ val q (fun z => off (part.localIn q (sub q z)))
  have saved : Rows.Kept u s t := by
    unfold Rows.Kept
    rw [data,byteView_write64,h.sp]
    exact fun q hit => Crypto.BlsPairingCheck.outside_store _ _ val q
      (fun z => part.disjoint q ⟨sub q z,hit⟩)
  exact ⟨⟨h.data.stack stackOnly,h.slots.keep fit saved,k.regs.trans h.regs,k.live.trans h.live⟩,
    fun a q hit => stackOnly q (fun z => room.space.scratch q
      ⟨z,(Arena.usable room.space.valid room.ready a).inside q hit⟩)⟩

#print axioms StateAt.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
