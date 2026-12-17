import Proofs.BlsSkToPk.RISCVChildRun
import Proofs.KzgComputeBlobKzgProof.RISCVOpeningData
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

namespace Opening

variable {st : TrustedSetup} (e : Opening c st u)

include e in
theorem route : Delegated (scope rom base s size) (openingScope c u) :=
  opening_route e.call e.args

private theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

include e in
theorem link : Crypto.Kzg.ProofImpl.RISCV64.Link (openingContext c u) := by
  exact ⟨aligned_return (u.reg 1#5) e.call.link⟩

noncomputable def platform (env : Environment rom base s size) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) : Crypto.Kzg.ProofImpl.RISCV64.Platform (openingContext c u) where
  rom := openingROM c u
  separate := opening_apart (u := u) (c := c) e.call e.args
  held := e.image.held
  cpu := u
  machine := m
  board := board
  state := state
  seen := rfl
  ram := fun p hit => env.ram p (e.route.protects p hit)
  code := (e.loaded u e.call.fixed e.args).2.1
  place := (e.loaded u e.call.fixed e.args).2.2

noncomputable def caller (env : Environment rom base s size) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) : Crypto.Kzg.ProofImpl.RISCV64.Caller (openingBase base) where
  ctx := openingContext c u
  pc := e.args.pc
  platform := e.platform env board state
  linearROM := rom
  setup := st
  ready ext := by
    have placed := e.image.installation ((e.platform env board state).session ext) rfl
    exact ⟨⟨opening_ready e.call e.args e.image,trivial,placed.1,e.valid,
      e.installed⟩,e.link,placed.2.1,placed.2.2⟩

open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)

noncomputable def context (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) : (e.caller env board state).Environment where
  schedule := restrictSchedule (shifted env.schedule tick) e.route.protects
  event i := env.event (tick + i)
  permitted i z := Crypto.Kzg.ComputeCells.RISCV64.restrict_event e.route (env.permitted (tick + i) z)

end Opening
#print axioms Opening.caller

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
