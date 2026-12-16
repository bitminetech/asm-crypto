import Proofs.KzgFrAdd.X86Equal
import Proofs.KzgFrSub.X86Equal

namespace Crypto.Kzg.FrAdd.X86_64.Quotient
open X86 Crypto.Baseline
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt loaded Replay ScheduledExecution dataAccesses fetch_agrees local_memory_effect)
open Crypto.X86_64 (ReadsAgree)
open Crypto.Kzg.FrSub (modulus modulusWords)
open EthLib.Base.ByteOrder (toLE)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

theorem grants {base : Val} (c : Invocation base) : Grants base c.authority 0 c.cpu := by
  have size : byteLength x86Instructions = 104 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun _ i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun _ i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

def SerialResult (s out : Cpu) : Prop :=
  byteView out.mem = writeLimbs (byteView s.mem) (resultAddr s) (answer s) ∧
    out.ms = none ∧ out.rip = s.mem.readSize .q (stackAddr s) ∧
    out.regs.get .rsp = stackAddr s + 8#64 ∧
    out.regs.get .rax = 0 ∧
    ∀ r ∉ .rsp :: clobbers, out.regs.get r = s.regs.get r

theorem nativeEffect {base : Val} (c : Invocation base) : SerialResult c.cpu (run c.cpu) := by
  have pool : readLimbs c.cpu.mem (constantAddr c.cpu.rip) = modulusWords := by
    rw [c.pc]
    exact c.constantMatch
  exact serial_effect c.cpu c.live pool c.valid c.rightValid (linkOutside c) c.returnCanonical

theorem native_path {base : Val} (c : Invocation base) :
    ∃ events, Crypto.P256.ModAdd.X86_64.Replay x86Instructions base c.authority c.cpu program events (run c.cpu) :=
  path c.pc c.code c.live (grants c) c.executableReadOnly

end Crypto.Kzg.FrAdd.X86_64.Quotient

namespace Crypto.Kzg.FrSub.X86_64.Quotient
open X86 Crypto.Baseline
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt loaded Replay ScheduledExecution dataAccesses fetch_agrees local_memory_effect)
open Crypto.X86_64 (ReadsAgree)
open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

theorem grants {base : Val} (c : Invocation base) : Grants base c.authority 0 c.cpu := by
  have size : byteLength x86Instructions = 100 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun _ i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun _ i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

def SerialResult (s out : Cpu) : Prop :=
  byteView out.mem = writeLimbs (byteView s.mem) (resultAddr s) (answer s) ∧
    out.ms = none ∧ out.rip = s.mem.readSize .q (stackAddr s) ∧
    out.regs.get .rsp = stackAddr s + 8#64 ∧
    out.regs.get .rax = 0 ∧
    ∀ r ∉ .rsp :: clobbers, out.regs.get r = s.regs.get r

theorem nativeEffect {base : Val} (c : Invocation base) : SerialResult c.cpu (run c.cpu) := by
  have pool : readLimbs c.cpu.mem (constantAddr c.cpu.rip) = modulusWords := by
    rw [c.pc]
    exact c.constantMatch
  exact serial_effect c.cpu c.live pool (linkOutside c) c.returnCanonical

theorem native_path {base : Val} (c : Invocation base) :
    ∃ events, Crypto.Kzg.FrSub.X86_64.Replay x86Instructions base c.authority c.cpu program events (run c.cpu) :=
  path c.pc c.code c.live (grants c) c.executableReadOnly

end Crypto.Kzg.FrSub.X86_64.Quotient
