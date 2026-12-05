import Proofs.BlsFpPow.ARMLinked
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)

inductive LatchSite where
  | scan | first | round

def LatchSite.offset : LatchSite → Nat
  | .scan => 176
  | .first => 272
  | .round => 396

def LatchSite.code : LatchSite → List Instr
  | .scan => scanLatch
  | .first => firstLatch
  | .round => roundLatch

theorem LatchSite.fetched (site : LatchSite) : Checked site.offset site.code := by
  cases site <;> decide +kernel

private theorem LatchSite.public_code (site : LatchSite) : checkPublicFragment [21#5] site.code = true := by
  cases site <;> decide +kernel

theorem LatchSite.paired (site : LatchSite) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : (runDecoded site.code s).status = .Running) (liveT : (runDecoded site.code t).status = .Running)
    (stack : s.sp = t.sp) (index : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded site.code s) ∧
      LinkedExecution (imageAt base) t events (runDecoded site.code t) := by
  obtain ⟨_, nativeS, pathS⟩ := wrapper_fragment site.fetched pcS codeS liveS
  obtain ⟨_, nativeT, pathT⟩ := wrapper_fragment site.fetched pcT codeT liveT
  have known : PublicRegisters [21#5] s t := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact index
  have noFlags : Crypto.AES128CTR.ARM64.needsFlags site.code = false := by cases site <;> rfl
  have flags : Crypto.AES128CTR.ARM64.needsFlags site.code = true → s.pstate = t.pstate := by
    rw [noFlags]
    intro h
    contradiction
  have trace := (replay_public nativeS nativeT known flags site.public_code).1
  have length : site.code.length = 2 := by cases site <;> rfl
  exact ⟨_, nativeS.event_count.trans length, pathS, trace.symm ▸ pathT⟩

end Crypto.BlsFpPow.ARM64
