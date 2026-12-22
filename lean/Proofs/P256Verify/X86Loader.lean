import Proofs.P256ECDH.X86LoadResult
namespace Crypto.P256.Verify.X86_64.Loader
open Crypto.P256.ECDH
open Crypto.P256.ECDH.X86_64 (LoadedPeer coordinates_of_encoding initialKey)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (bytesAt output_bytes)
open Crypto.P256.PointLoad.X86_64 (Resources clipped OrdinaryReturn inputAt outputAt borrowScope widen_serial clipped_subset)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

theorem restore_peer {base : Val} (c : Resources base) {out : Cpu} {events}
    (run : LinkedReplay (PointLoad.X86_64.family base) (clipped c).authority c.cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    LinkedReplay (PointLoad.X86_64.family base) c.authority c.cpu events out ∧ LoadedPeer base c.cpu out := by
  obtain ⟨body,r⟩ := result.frame
  refine ⟨(widen_serial (clipped_subset c) run),r.pc,r.stack,r.restored,r.live,
    fun p hp => run.keeps_unwritable p (fun w => hp ((clipped c).permissions.write _ w)),?_⟩
  have h := result.functional
  change (match PointLoad.reference (initialKey c.cpu) with
    | none => out.regs.get .rax = 5#64
    | some v => out.regs.get .rax = 0#64 ∧ output_bytes (byteView out.mem) (outputAt c.cpu).base = v) at h
  rw [load_eq] at h
  cases hp : basePoint (initialKey c.cpu) with
  | none => rw [hp] at h; exact h
  | some q =>
    rw [hp] at h
    dsimp only [Option.map] at h
    exact ⟨h.1,coordinates_of_encoding _ _ _ h.2⟩

end Crypto.P256.Verify.X86_64.Loader
