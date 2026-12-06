import Proofs.Ed25519PublicKey.RISCV64CallerExpansionRootFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.SHA512Block.RISCV64 (wordOffset seedWrapperReturned)
open Crypto.Ed25519.PublicKey (CallerGeometry)

attribute [local irreducible] publicKeyExpanded publicKeySaved publicKeyExpandEntry seedWrapperReturned
  expandSeedHashEntry expandSave runPrune

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerExpansion_keepsRootSaveCells {s : CPU} {seed : Vector UInt8 32}
    (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (publicKeyExpanded s).mem.cells p = (publicKeySaved s).mem.cells p := by
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have body := callerExpansion_bodyFromCaller (s := s) (seed := seed) call geometry bytes wrapped i j
  have start := rootExpansionPrologue_keepsSaveCells s i j
  exact rootExpansionCellPaths s p body start



end Crypto.Ed25519.PublicKey.RISCV64
