import Proofs.Secp256k1Sign.RISCVSchedules
import Proofs.Secp256k1Sign.RISCVMacBudget

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference tested framed expected
open PointAdd.RISCV64 (fieldCode)

variable {base events b} {s t : CPU}

private theorem args_cost (j : Fin 9) (s : CPU) :
    (scalarEvents j s).length ≤ 32 := by
  simp only [scalarEvents,List.length_append,PointMul.RISCV64.observations_length,List.length_singleton]
  exact (by decide +kernel : ∀ k : Fin 9, (args (scalarAt k)).length + 1 ≤ 32) j

private theorem point_cost (j : Bool) (s : CPU) :
    (pointEvents j s).length ≤ 32 := by
  simp only [pointEvents,List.length_append,PointMul.RISCV64.observations_length,List.length_singleton]
  cases j <;> decide +kernel

theorem ScalarPath.cost {j v} (p : ScalarPath base j s v events t) :
    events.length ≤ 500000 := by
  cases p with
  | @leaf j s v b h =>
    have cost : (fieldCode (fieldKind j)).length ≤ 4096 := by
      rcases field_kind j with add|mul
      · rw [add]; decide +kernel
      · rw [mul]; decide +kernel
    have size : (leafEvents j (scalarEntry j s)).length ≤ 4096 := by
      rw [leafEvents,Crypto.AES128CTR.RISCV64.observations_length]
      exact cost
    rw [leafTrace,List.length_append]
    have := args_cost j s
    omega
  | @power s v t h =>
    have cost : h.start.call.invocation.trace.length ≤ 499968 := Nat.le_trans
      (PointAffine.RISCV64.power_bound h.start.call.invocation) (by decide +kernel)
    rw [PowerStart.trace,List.length_append]
    exact Nat.add_le_add (args_cost 6 s) cost

theorem ScalarRun.cost {js v} (p : ScalarRun base js s v events t) :
    events.length ≤ js.length * 500000 := by
  induction p with
  | done => exact Nat.le_refl _
  | next f _ ih =>
    rw [List.length_append,List.length_cons]
    have := f.cost
    omega

theorem Calculation.cost {d e nonce} (p : Calculation base s d e nonce events t) :
    events.length ≤ 4501024 := by
  cases p with
  | path _ f body _ =>
    have size : (residueTrace s).length ≤ 1024 := by rw [residueTrace,PointMul.RISCV64.observations_length]; decide +kernel
    have sub := body.cost
    rw [List.length_finRange] at sub
    rw [List.length_append]
    omega

theorem GeneratorPath.cost {k} (p : GeneratorPath base s k events t) :
    events.length ≤ 8800064 := by
  cases p with
  | @run u t first second _ l g =>
    have left : first.length ≤ 8300000 := Nat.le_trans l.count (by decide +kernel)
    have right : second.length ≤ 500000 := Nat.le_trans g.count (by decide +kernel)
    have := point_cost true s
    have := point_cost false u
    simp only [List.length_append]
    omega

theorem CandidatePath.cost {d e z} (p : CandidatePath base s d e z events t) :
    events.length ≤ 8801088 := by
  cases p with
  | run _ _ points =>
    have size : (stageTrace s).length ≤ 1024 := by rw [stageTrace,PointMul.RISCV64.observations_length]; decide +kernel
    rw [List.length_append]
    exact Nat.add_le_add size points.cost

theorem DrawPath.cost {d e z} (p : DrawPath base s d e z events t) :
    events.length ≤ 13303136 := by
  cases p with
  | run point arithmetic select =>
    rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add point.cost arithmetic.cost) select.bound

theorem Trial.cost {d e n st z} (p : Trial base s d e n st z events t)
    (h : DigestBudget base b) : events.length ≤ b + 13303136 := by
  cases p with
  | run _ mac body =>
    rw [List.length_append]
    exact Nat.add_le_add (h mac) body.cost

theorem RefreshPath.cost {d e st tail byte} (p : RefreshPath base s d e st tail byte events t)
    (h : DigestBudget base b) : events.length ≤ b + b := by
  cases p with
  | run _ one two =>
    rw [List.length_append]
    exact Nat.add_le_add (h one) (h two)

theorem RetryPath.cost {d e n st z} (p : RetryPath base s d e n st z events t)
    (h : DigestBudget base b) : events.length ≤ 32 + (b + b) := by
  cases p with
  | run _ _ refresh =>
    rw [List.length_append,retryTrace,PointMul.RISCV64.observations_length]
    exact Nat.add_le_add (show retryControl.length ≤ 32 by decide +kernel) (refresh.cost h)

theorem RoundPath.cost {d e n st z} (p : RoundPath base s d e n st z events t)
    (h : DigestBudget base b) : events.length ≤ 3 * b + 13303200 := by
  cases p with
  | run pick refresh _ size =>
    rw [List.length_append,List.length_append]
    have drawCost := pick.cost h
    have updateCost := refresh.cost h
    omega

theorem LoopPath.cost {d e n st z} (p : LoopPath base d e n s st z events t)
    (h : DigestBudget base b) : events.length ≤ n * (3 * b + 13303200) := by
  induction p with
  | done => simp
  | next f _ ih =>
    rw [List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (f.cost h)

theorem FirstPath.cost {d e tail} (p : FirstPath base s d e tail events t)
    (h : DigestBudget base b) : events.length ≤ 2 * b + 64 := by
  cases p with
  | run _ path _ opening closing =>
    rw [List.length_append,List.length_append]
    have := path.cost h
    omega

theorem SeedPath.cost {d e tail} (p : SeedPath base s d e tail events t)
    (h : DigestBudget base b) : events.length ≤ 4 * b + 128 := by
  cases p with
  | run one two _ size =>
    rw [List.length_append,List.length_append]
    have k := one.cost h
    have v := two.cost h
    omega

theorem BodyPath.cost {d e key hash} (p : BodyPath base s d e key hash events t)
    (h : DigestBudget base b) : events.length ≤ 52 * b + 212851328 := by
  cases p with
  | run setup rounds =>
    rw [List.length_append]
    have init := setup.cost h
    have main := rounds.cost h
    omega

theorem SignPath.cost (p : SignPath base s events t)
    (h : DigestBudget base b) : events.length ≤ 52 * b + 212855424 := by
  cases p with
  | reject _ size => omega
  | accept path =>
    cases path with
    | run _ m _ pre post =>
      cases m with
      | run _ body setup =>
        simp only [List.length_append]
        have main := body.cost h
        omega

theorem uniform_instructions (base : BitVec 64) : ∃ bound : Nat,
    ∀ {s events t}, SignPath base s events t → events.length ≤ bound := by
  obtain ⟨b,h⟩ := digest_budget base
  exact ⟨52 * b + 212855424,fun path => path.cost h⟩

end Crypto.Secp256k1.Sign.RISCV64
