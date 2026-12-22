import Proofs.Secp256k1Verify.ARMMatchTrace

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
open PointAdd.ARM64 (fieldCode)

variable {base events} {s t : State}

private theorem args_cost (j : Fin 8) (s : State) :
    (scalarEvents j s).length ≤ 32 := by
  simp only [scalarEvents,List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length,List.length_singleton]
  exact (by decide +kernel : ∀ k : Fin 8, (args (scalarAt k)).length + 1 ≤ 32) j

private theorem point_cost (j : Stage) (s : State) :
    (pointEvents j s).length ≤ 32 := by
  simp only [pointEvents,List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length,List.length_singleton]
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
      rw [leafEvents,Crypto.HMACSHA256.ARM64.decodedEvents_length]
      exact cost
    rw [leafTrace,List.length_append]
    have := args_cost j s
    omega
  | @power s v t h =>
    have cost : h.start.call.invocation.trace.length ≤ 499968 := Nat.le_trans
      h.start.call.invocation.trace_bound (by decide +kernel)
    rw [PowerStart.trace,List.length_append]
    exact Nat.add_le_add (args_cost 1 s) cost

theorem ScalarRun.cost {js v} (p : ScalarRun base js s v events t) :
    events.length ≤ js.length * 500000 := by
  induction p with
  | done => exact Nat.le_refl _
  | next f _ ih =>
    rw [List.length_append,List.length_cons]
    have := f.cost
    omega

theorem PointPath.cost {j k q} (p : PointPath base s j k q events t) :
    events.length ≤ 17116128 := by
  cases p with
  | @run u v w t f g h l first second add finish =>
    have hf : f.length ≤ 8300000 := Nat.le_trans first.count (by decide +kernel)
    have hg : g.length ≤ 8300000 := Nat.le_trans second.count (by decide +kernel)
    have hh : h.length ≤ 16000 := Nat.le_trans add.count (by decide +kernel)
    have hl : l.length ≤ 500000 := Nat.le_trans finish.count (by decide +kernel)
    have := point_cost .generator s
    have := point_cost .peer u
    have := point_cost .combine v
    have := point_cost .normalize w
    simp only [List.length_append]
    omega

theorem Calculation.cost {r z e q} (p : Calculation base s r z e q events t) :
    events.length ≤ 21116128 := by
  cases p with
  | run fields points _ =>
    have h := fields.cost
    rw [List.length_finRange] at h
    rw [List.length_append]
    exact Nat.add_le_add h points.cost

end Crypto.Secp256k1.Verify.ARM64
