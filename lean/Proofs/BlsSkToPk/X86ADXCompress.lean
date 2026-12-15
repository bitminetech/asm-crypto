import Proofs.BlsSkToPk.Product
import Proofs.BlsSkToPk.X86Widen
import Proofs.BlsG1Compress.X86ADXEqual

namespace Crypto.BlsSkToPk.X86_64.ADX

open Crypto.BlsG1Compress.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem compression_pair {base : Val} (a b : Caller base) (same : SamePublic a.cpu b.cpu) :
    ∃ x y events, events.length ≤ instructionBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu events x ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu events y ∧
      SerialResult a.cpu x ∧ SerialResult b.cpu y := by
  obtain ⟨x,y,e,h,p,q,r,t⟩ := completed_pair (clip a) (clip b) same
  exact ⟨x,y,e,h,widen p (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
    widen q (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),r,t⟩

theorem point_read (s : Cpu) : point s = BlsG1Double.readPoint (byteView s.mem) (s.regs.get .rdi) := by
  simp only [point,input,Crypto.BlsFpMul.X86_64.readLimbs,BlsG1Double.readPoint,
    Crypto.BlsFpNeg.ARM64.readWords,byteView_read64]
  rfl

end Crypto.BlsSkToPk.X86_64.ADX
