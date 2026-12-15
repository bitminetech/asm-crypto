import Proofs.Secp256k1LiftX.X86Restore

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.X86_64.Linked (LinkedReplay)

open Crypto.HMACSHA256.X86_64 (returnSlots)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_of_events DataPermitted popData return_observations)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)

theorem Invocation.exit_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s)
    {u : Cpu} (d : Result base s u) : DataGrants a leave u := by
  apply data_grants_of_events (return_observations u 200#64 7 d.regs.live)
  let offsets : List Nat := [416,424,432,440,448,456]
  have slots : popData returnSlots (u.regs.get .rsp + 200#64) =
      offsets.map (fun off => ⟨false,(stackBuffer s).base + BitVec.ofNat 64 off,8⟩) ++
        [⟨false,(returnBuffer s).base,8⟩] := by
    rw [d.regs.stack,local_base]
    simp [offsets,returnSlots,popData,Crypto.Poly1305.X86_64.readWord,stackBuffer,returnBuffer,
      stackRegion,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceAdd]
  rw [slots]
  intro event member
  rcases List.mem_append.mp member with localArea | link
  · obtain ⟨offset,found,rfl⟩ := List.mem_map.mp localArea
    have each : ∀ off ∈ offsets, off + 8 ≤ 464 := by decide +kernel
    exact checked_access false c.stackRead.extent c.stackRead.read offset 8 (each offset found)
  · obtain rfl := List.mem_singleton.mp link
    simpa using checked_access (a := a) false c.returns.extent c.returns.read 0 8 (by decide : 8 ≤ 8)

def leaveTrace (u : Cpu) := parentTrace leave u

theorem Invocation.exit_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (d : Result base s u) :
    LinkedReplay (family base) a u (leaveTrace u) (execute leave u) ∧ Returned s u (execute leave u) := by
  have ret := c.restore d
  exact ⟨c.block path epilogue_checked d.next (c.exit_grants d) ret.live,ret⟩

theorem leave_public {base : BitVec 64} {a b : Authority} {s t : Cpu} {u v : Cpu} {p q}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t)
    (runA : LinkedReplay (family base) a s p u) (runB : LinkedReplay (family base) b t q v)
    (x : Result base s u) (y : Result base t v) :
    leaveTrace u = leaveTrace v := by
  have stack := x.regs.stack.trans ((congrArg (fun w => w.locals.base) same.work_eq).trans y.regs.stack.symm)
  have pc := x.next.trans y.next.symm
  apply parent_public epilogue_checked pc (left.restore x).live (right.restore y).live
  unfold leave
  rw [return_observations _ _ _ x.regs.live,return_observations _ _ _ y.regs.live,stack]

end Crypto.Secp256k1.LiftX.X86_64
