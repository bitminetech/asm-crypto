import Proofs.KzgRecoverCellsAndKzgProofs.X86PointState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView_write64)

theorem store (h : Core l v u ys s) (k : Factors.Same s t) (n : Nat) (le : n ≤ 24) (d : Address)
    (data : t.mem = s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 n) d) :
    Core l v u ys t ∧ ∀ a, Unchanged (byteView s.mem) (byteView t.mem) (area l v a) := by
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
  have areas : ∀ a, Unchanged (byteView s.mem) (byteView t.mem) (area l v a) :=
    fun a q hit => stackOnly q (fun z => room.space.scratch q
      ⟨z,(Arena.usable room.space.valid room.ready a).inside q hit⟩)
  exact ⟨⟨h.data.keep (h.data.table.stack stackOnly) (areas .roots),h.slots.keep fit saved,
    k.regs.trans h.regs,k.live.trans h.live⟩,areas⟩

theorem setIndex (h : Core l v u ys s) (ptr : Ptr p l v t) (fixed : Keep s t)
    (buf : Buffers l v ys.toArray p i (byteView s.mem))
    (data : t.mem = s.mem.writeSize .q (Rows.addr s) (BitVec.ofNat 64 i)) :
    StateAt p l v u ys i t := by
  obtain ⟨core,same⟩ := store h (Factors.fixed fixed) 8 (by decide) _ data
  refine ⟨core,ptr,?_,buf.keep h.data.table.room same⟩
  erw [index,fixed.1,data,Rows.addr,Crypto.X86_64.read64_write64]

structure Advanced (p : Stage) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Core l v u ys s where
  ptr : Ptr p l v s
  iter : index s = BitVec.ofNat 64 i
  buffers : Buffers l v ys.toArray p (i+1) (byteView s.mem)

theorem StateAt.wrote (h : StateAt p l v u ys i s) (hi : i < 8192) (keep : Keep s t)
    (value : residue (byteView s.mem) (area l v (temp false)).base = encodeValue (Pointwise.term v ys.toArray p i hi))
    (copy : Transfer.Copied (area l v (temp false)).base (Pointwise.target l v i).base 32 (byteView s.mem) (byteView t.mem)) :
    Advanced p l v u ys i t := by
  obtain ⟨f,buf⟩ := h.buffers.next h.data.table.room hi value copy
  obtain ⟨core,ptr,idx⟩ := h.preserve keep f (by decide)
  exact ⟨core,ptr,idx,buf⟩

#print axioms store
#print axioms setIndex
#print axioms StateAt.wrote
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
