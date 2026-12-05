import Proofs.BlsFpPow.ARMCopyPath
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries series_events WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem copy_observations {s : State} {dst src : Word} (rights : CopyAccess s dst src)
    (target : pairTarget s = dst) (source : pairSource s = src) :
    decodedEvents copy48 s = pairEventsSeries 3 s.pc s.sp src dst := by
  have grants : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 6 := by
    intro i fits
    change s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [source, target]
    exact ⟨rights.readable ⟨i, fits⟩, rights.writable ⟨i, fits⟩⟩
  have seen := series_events 3 s grants
  change decodedEvents copy48 s = pairEventsSeries 3 s.pc s.sp (pairSource s) (pairTarget s) at seen
  rwa [source, target] at seen

theorem CopySite.paired (site : CopySite) {base dst src : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (left : CopyAccess s dst src) (right : CopyAccess t dst src)
    (toS : pairTarget s = dst) (toT : pairTarget t = dst)
    (fromS : pairSource s = src) (fromT : pairSource t = src) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 t) := by
  have effectS := left.effect toS fromS
  have effectT := right.effect toT fromT
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment site.fetched pcS imageS (effectS.live.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment site.fetched pcT imageT (effectT.live.trans liveT)
  have eq := replayS.decoded_events.trans ((copy_observations left toS fromS).trans
    ((congrArg₂ (fun pc stack => pairEventsSeries 3 pc stack src dst) (pcS.trans pcT.symm) sp).trans
      ((copy_observations right toT fromT).symm.trans replayT.decoded_events.symm)))
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

end Crypto.BlsFpPow.ARM64
