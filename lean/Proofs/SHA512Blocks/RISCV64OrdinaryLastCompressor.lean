import Proofs.SHA512Blocks.RISCV64OrdinaryLastDispatch

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr CPU)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryLastSubcall {base : Addr} (c : Invocation base) :
    Subcall (lastEntry (lengthEntry c)) 1#64 := by
  let d := ordinaryLastDispatch c
  obtain ⟨_, prior⟩ := ordinaryLastDispatch_borrowed c
  have even : ((lastEntry (lengthEntry c)).reg 1#5).toNat % 2 = 0 := by
    rw [d.link]
    exact forwardEven base 704 (by have := c.caller.imageAligned; omega) (by decide)
  exact finalCompressorSubcall c ⟨d.pc, d.stack, d.state, d.input, d.count⟩ prior even d.one

set_option maxRecDepth 16384 in
theorem ordinaryLastReturn_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (lastReturned (lengthEntry c)) := by
  obtain ⟨_, prior⟩ := ordinaryLastDispatch_borrowed c
  let sub := ordinaryLastSubcall c
  have rights := c.scoped.preserved prior.permissions
  obtain ⟨_, native, _, _⟩ := sub.publicTrace sub rights rights ⟨rfl, fun _ _ => rfl⟩
  exact ⟨_, prior.append native⟩

theorem ordinaryLastReturnPC {base : Addr} (c : Invocation base) :
    (lastReturned (lengthEntry c)).pc = base + 704#64 :=
  (ordinaryLastSubcall c).abi.pc.trans (ordinaryLastDispatch c).link

end Crypto.SHA512Blocks.RISCV64.Caller
