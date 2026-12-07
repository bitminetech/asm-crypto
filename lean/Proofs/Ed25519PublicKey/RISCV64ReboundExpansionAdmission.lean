import Proofs.Ed25519PublicKey.RISCV64ReboundCallerSHA

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (Authority BorrowScope)
open Crypto.SHA512Blocks.RISCV64.Caller (CallerEntry logicalState callMemory)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem reboundExpand_fromSail {s : CPU} {seed : Vector UInt8 32}
    {scope : BorrowScope} {shaBase : Addr} {a : Authority}
    (entry : PublicKeyEntryMemory s)
    (prelude : ExpandSetupPlacement (publicKeyExpandEntry s))
    (rights : ScopedPermissions scope s.mem)
    (machine : Machine) (board : ScalarBoard machine) (agrees : StateAgrees machine s)
    (caller : CallerEntry shaBase (reboundHashEntry (publicKeyExpandEntry s)) (descriptor seed) 56 a)
    (ram : ∀ p, (callMemory shaBase (reboundHashEntry (publicKeyExpandEntry s)) 56).scope.protected p → RAMWindow p 1)
    (text : RAMWindow shaBase 3032)
    (allowed : PhysicalGrants
      ((logicalState (callMemory shaBase (reboundHashEntry (publicKeyExpandEntry s)) 56)
        (descriptor seed) (reboundHashEntry (publicKeyExpandEntry s))).mem)
      (reboundHashEntry (publicKeyExpandEntry s)).mem)
    (included : ∀ p, (callMemory shaBase (reboundHashEntry (publicKeyExpandEntry s)) 56).scope.protected p →
      scope.protected p)
    (tail : ExpandAfterSeedMemory (s.pc + 880#64) (reboundHashEntry (publicKeyExpandEntry s))) :
    Nonempty (ReboundExpandEntry (s.pc + 880#64) shaBase scope (publicKeyExpandEntry s) seed) := by
  let expand := publicKeyExpandEntry s
  have same : PublicFlow [0, 2, 10, 11] s s := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, entered, _, visible, _⟩ := reboundRootExpandEntry_matched entry entry rights rights same
  have holds : ScopedPermissions scope expand.mem := rights.preserved entered.permissions
  have shown : PublicFlow [0, 2, 10, 11] expand expand := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, ran, _, _, _⟩ := reboundExpandSetup_matched prelude prelude holds holds shown
  obtain ⟨sha⟩ := reboundSeed_fromSailPrefix (entered.append ran) machine board agrees caller ram text allowed included
  exact ⟨⟨prelude, sha, tail, holds⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
