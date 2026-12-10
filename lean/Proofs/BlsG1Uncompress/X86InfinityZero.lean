import Proofs.BlsG1Uncompress.X86OutputCopy
import Proofs.BlsFp12CyclotomicPow.X86Zero

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_prefix)
open Crypto.HMACSHA256.ARM64 (writeWords)

def zeroStart : List Instr :=
  [⟨.lea .q .rcx {base := some .rbp, disp := 96#64}, 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]
def zeroCode : List Instr := zeroStart ++ (List.replicate 6 zeroWord).flatten

theorem zero_code : (code.drop 56).take 14 = zeroCode := by decide +kernel

theorem zero_start (s : Cpu) (live : s.ms = none) :
    let out := execute zeroStart s
    out.regs.get .rcx = s.regs.get .rbp + 96#64 ∧ out.regs.get .rax = 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 6#64 := by
  let mid := {s with regs := s.regs.set .rcx (s.regs.get .rbp + 96#64), rip := s.rip + 4#64}
  have prepare : step ⟨.lea .q .rcx {base := some .rbp, disp := 96#64}, 4⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .rbp 96#64 4 live
  have ready : mid.ms = none := live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ ready]
  simp (config := {decide := true}) [Cpu.undefBit, mid, Regs.get_set_ne, BitVec.add_assoc, live]

theorem zero_output (s : Cpu) (live : s.ms = none) :
    byteView (execute zeroCode s).mem =
      writeWords (byteView s.mem) (s.regs.get .rbp + 96#64) (fun _ => 0#64) 6 := by
  let mid := execute zeroStart s
  have ready := zero_start s live
  have facts := zero_prefix mid ready.2.2.2.1 ready.2.1 6
  rw [zeroCode, execute_append]
  change byteView (execute (List.replicate 6 zeroWord).flatten mid).mem = _
  rw [facts.1, ready.1, ready.2.2.1]

theorem zero_output_bytes (s : Cpu) (live : s.ms = none) :
    (Crypto.BlsFpNeg.ARM64.readWords (byteView (execute zeroCode s).mem)
      (s.regs.get .rbp + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  rw [zero_output s live]
  let position := s.regs.get .rbp + 96#64
  let cleared := writeWords (byteView s.mem) position (fun _ => 0#64) 6
  have zero (i : Nat) (fits : i < 6) :
      cleared.read64 (position + BitVec.ofNat 64 (8 * i)) = 0 :=
    Crypto.HMACSHA256.ARM64.writeWords_word (byteView s.mem) position (fun _ => 0#64) 6 i fits (by decide)
  have h0 : cleared.read64 position = 0 := by simpa using zero 0 (by decide)
  have h1 : cleared.read64 (position + 8#64) = 0 := zero 1 (by decide)
  have h2 : cleared.read64 (position + 16#64) = 0 := zero 2 (by decide)
  have h3 : cleared.read64 (position + 24#64) = 0 := zero 3 (by decide)
  have h4 : cleared.read64 (position + 32#64) = 0 := zero 4 (by decide)
  have h5 : cleared.read64 (position + 40#64) = 0 := zero 5 (by decide)
  change (Crypto.BlsFpNeg.ARM64.readWords cleared position).bytes = _
  change (Crypto.BlsFpNeg.Words.mk (cleared.read64 position)
    (cleared.read64 (position + 8#64)) (cleared.read64 (position + 16#64))
    (cleared.read64 (position + 24#64)) (cleared.read64 (position + 32#64))
    (cleared.read64 (position + 40#64))).bytes = _
  rw [h0, h1, h2, h3, h4, h5]
  decide +kernel

theorem zero_output_outside (s : Cpu) (live : s.ms = none) (p : Val)
    (valid : (Crypto.BlsFp12Conjugate.copiedRegion (s.regs.get .rbp + 96#64) 6).Valid)
    (outside : ¬(Crypto.BlsFp12Conjugate.copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p) :
    (byteView (execute zeroCode s).mem).cells p = (byteView s.mem).cells p := by
  rw [zero_output s live]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ valid p outside)

end Crypto.BlsG1Uncompress.X86_64
