import Proofs.BlsG1Uncompress.X86AfterCubeCall
import Proofs.BlsFpSignBit.X86StandardEqual
import Proofs.BlsFpSignBit.X86ADXEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.X86_64.Linked (LinkedReplay)

section
open Crypto.BlsFpSignBit.X86_64.StandardCall

theorem paired_baseline_sign {base : Val}
    (a b : Invocation (afterCubeTarget base .sign)) (same : SamePublic a b) :
    ∃ events, LinkedReplay (family (afterCubeTarget base .sign)) a.authority a.cpu events (finished a) ∧
      LinkedReplay (family (afterCubeTarget base .sign)) b.authority b.cpu events (finished b) ∧
      (finished a).mem.readSize .q (outputRegion a.cpu).base =
        Crypto.BlsFpSignBit.reference (Crypto.BlsFpMul.X86_64.readLimbs a.cpu.mem (inputRegion a.cpu).base).bytes ∧
      (finished b).mem.readSize .q (outputRegion b.cpu).base =
        Crypto.BlsFpSignBit.reference (Crypto.BlsFpMul.X86_64.readLimbs b.cpu.mem (inputRegion b.cpu).base).bytes := by
  obtain ⟨frontA, mulA, backA, runA⟩ := a.native_path
  obtain ⟨frontB, mulB, backB, runB⟩ := b.native_path
  have matched := public_trace same runA runB
  exact ⟨events a frontA mulA backA, runA.linked, matched.symm ▸ runB.linked,
    a.signed_word runA.result, b.signed_word runB.result⟩

end

section
open Crypto.BlsFpSignBit.X86_64.ADX

theorem paired_adx_sign {base : Val}
    (a b : Invocation (afterCubeTarget base .sign)) (same : SamePublic a b) :
    ∃ events, LinkedReplay (family (afterCubeTarget base .sign)) a.authority a.cpu events (finished a) ∧
      LinkedReplay (family (afterCubeTarget base .sign)) b.authority b.cpu events (finished b) ∧
      (finished a).mem.readSize .q (outputRegion a.cpu).base =
        Crypto.BlsFpSignBit.reference (Crypto.BlsFpMul.X86_64.readLimbs a.cpu.mem (inputRegion a.cpu).base).bytes ∧
      (finished b).mem.readSize .q (outputRegion b.cpu).base =
        Crypto.BlsFpSignBit.reference (Crypto.BlsFpMul.X86_64.readLimbs b.cpu.mem (inputRegion b.cpu).base).bytes := by
  obtain ⟨frontA, mulA, backA, runA⟩ := a.native_path
  obtain ⟨frontB, mulB, backB, runB⟩ := b.native_path
  have matched := public_trace same runA runB
  exact ⟨events a frontA mulA backA, runA.linked, matched.symm ▸ runB.linked,
    a.signed_word runA.result, b.signed_word runB.result⟩

end

end Crypto.BlsG1Uncompress.X86_64
