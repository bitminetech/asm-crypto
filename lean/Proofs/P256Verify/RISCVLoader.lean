import Proofs.P256ECDH.RISCVLoadResult
import Proofs.P256Verify.LoadCode
namespace Crypto.P256.Verify.RISCV64.Loader
open Crypto.P256.ECDH
open Crypto.P256.ECDH.RISCV64 (LoadedPeer coordinates_of_encoding initialKey clipped_key)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad (bytesAt output_bytes)
open Crypto.P256.PointLoad.RISCV64 (Native FullPath Resources clipped OrdinaryReturn inputAt outputAt borrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restore_replay restricted_read8 restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

private theorem unclip {base : Addr} {c : Resources base} {s t actual : CPU} {events}
    (path : Native (clipped c) s events t) (h : s = view (borrowScope base c.cpu) actual) :
    ∃ out, FullPath base actual events out ∧ t = view (borrowScope base c.cpu) out ∧
      ∀ p, ¬(borrowScope base c.cpu).exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.empty _,h,fun _ _ => rfl⟩
  | @segment i s t events geometry run =>
    obtain ⟨out,ran,see,frame⟩ := restore_replay run actual h
    exact ⟨out,.segment ran,see,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,a,hm,fa⟩ := first h
    obtain ⟨out,b,ho,fb⟩ := last hm
    exact ⟨out,.append a b,ho,fun p hp => (fb p hp).trans (fa p hp)⟩

theorem restore_peer {base : Addr} (c : Resources base) {out : CPU} {events}
    (native : Native (clipped c) (clipped c).cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ final, Replay (LoadCode.imagesAt base) c.cpu events final ∧ LoadedPeer base c.cpu final := by
  obtain ⟨final,path,h,frame⟩ := unclip (actual := c.cpu) native rfl
  subst out
  obtain ⟨body,r⟩ := result.frame
  refine ⟨final,LoadCode.embed_load path,⟨r.pc,r.stack,r.restored,frame,?_⟩⟩
  have value := result.functional
  change (match PointLoad.reference (initialKey (clipped c).cpu) with
    | none => final.reg 10 = 5#64
    | some b => final.reg 10 = 0#64 ∧
        output_bytes (view (borrowScope _ c.cpu) final).mem (outputAt c.cpu).base = b) at value
  rw [clipped_key,load_eq] at value
  cases h : basePoint (initialKey c.cpu) with
  | none => rw [h] at value; exact value
  | some q =>
    rw [h] at value
    simp only [Option.map_some] at value
    refine ⟨value.1,coordinates_of_encoding _ _ _ ?_⟩
    simpa only [output_bytes,readLimbs,view_mem,restricted_read64] using value.2

end Crypto.P256.Verify.RISCV64.Loader
