import Proofs.Ed25519PointAdd.X86Entry
import Proofs.Ed25519PointEncode.X86TailReplay

namespace Crypto.Ed25519.PointAdd.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedCallView SeedCallPlacement
  seedDecode seedCall seedCallAccess machineSeedCall_replays)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText observedDataGrants)

def displacement (i : Cursor) : Val :=
  BitVec.ofNat 64 (fieldOffset (stage i).operation) - BitVec.ofNat 64 (callSite i + 5)

set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

theorem checkedArguments (i : Cursor) :
    checkedFragment seedDecode instructions (callStart i) (argumentCode i) = true := by
  fin_cases i <;> decide +kernel

theorem argumentGrants (i : Cursor) (auth : Authority) (s : Cpu) :
    observedDataGrants auth (argumentCode i) s := by
  fin_cases i <;> simp [argumentCode, stage, stages, setup, observedDataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem argumentPlacement (i : Cursor) {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (text : loaded instructions base s)
    (code : CodeAuthority instructions base auth) (live : s.ms = none) :
    MachineSeedAccess seedDecode instructions base auth s (argumentCode i) :=
  fragmentPlacement_fromText (checkedArguments i) pc text code (argumentGrants i auth s) (arguments i s pc live).live

theorem argumentPC (i : Cursor) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (live : s.ms = none) :
    (run (argumentCode i) s).rip = base + BitVec.ofNat 64 (callSite i) := by
  rw [(arguments i s pc live).pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

def called (i : Cursor) (s : Cpu) : Cpu := step (seedCall (displacement i)) (run (argumentCode i) s)

theorem callTarget (i : Cursor) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (live : s.ms = none) :
    (run (argumentCode i) s).rip + 5#64 + displacement i = childBase base (stage i).operation := by
  rw [argumentPC i pc live, childBase, displacement]
  simp only [BitVec.ofNat_add]
  bv_omega

theorem callDecode (i : Cursor) :
    Crypto.X86_64.FieldReplay.decodeAt seedDecode instructions (callSite i) = some (seedCall (displacement i)) := by
  fin_cases i <;> decide +kernel

theorem returnOffset (i : Cursor) : callSite i + 5 < byteLength instructions := by
  fin_cases i <;> decide +kernel

theorem callPlacement (i : Cursor) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (text : loaded instructions base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64) :
    SeedCallPlacement instructions base c.auth (run (argumentCode i) s) (callSite i) (displacement i) := by
  let args := arguments i s pc live
  have canonicalTarget : canonical (childBase base (stage i).operation) = true :=
    c.addresses _ (.inl (.inr (.inl ⟨_, by
      have h := caller_region_contains_offset _ (c.childFits (stage i).operation) 0
        (show 0 < byteLength (childBytes (stage i).operation) from by cases (stage i).operation <;> decide +kernel)
      simpa [childRegion] using h⟩)))
  refine ⟨argumentPC i pc live,
    fragment_keepsText (argumentPlacement i pc text c.wrapperCode live) c.wrapperCode text,
    args.live, ⟨?_, ?_⟩, (callTarget i pc live).symm ▸ canonicalTarget⟩
  · rintro p ⟨j, fit, rfl⟩
    change j < 5 at fit
    rw [argumentPC i pc live, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fitCode := returnOffset i
    exact c.wrapperCode.code _ (by omega)
  · intro access found p hit
    simp only [seedCallAccess, List.mem_singleton] at found
    subst access
    obtain ⟨j, fit, rfl⟩ := hit
    change j < 8 at fit
    rw [args.stack, stack]
    have address : c.cpu.regs.get .rsp - 632#64 - 8#64 + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (72 + j) := by
      change c.cpu.regs.get .rsp - 632#64 - 8#64 + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 712#64 + BitVec.ofNat 64 (72 + j)
      rw [BitVec.ofNat_add]
      bv_omega
    rw [address]
    have within := caller_region_contains_offset _ c.stackValid (72 + j) (by change 72 + j < 712; omega)
    exact ⟨c.addresses _ (.inr (.inl within)), c.stackWrite _ within⟩

theorem directPath (i : Cursor) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (text : loaded instructions base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64) :
    MachineSeedCallView seedDecode instructions base c.auth (run (argumentCode i) s)
      (called i s) (displacement i) :=
  machineSeedCall_replays seedDecode instructions base c.auth _ _ _
    (by fin_cases i <;> decide +kernel) (callDecode i) (callPlacement i c pc text live stack)

structure CallState (i : Cursor) (base : Val) (s out : Cpu) : Prop where
  left : out.regs.get .rdi = slotAddress base s (stage i).left
  right : out.regs.get .rsi = slotAddress base s (stage i).right
  destination : out.regs.get .rdx = slotAddress base s (stage i).dst
  stack : out.regs.get .rsp = s.regs.get .rsp - 8#64
  output : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = childBase base (stage i).operation
  returnWord : out.mem.readSize .q (out.regs.get .rsp) = base + BitVec.ofNat 64 (callSite i + 5)
  live : out.ms = none
  memory : out.mem = (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (callSite i + 5)))

theorem calledEffect (i : Cursor) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (text : loaded instructions base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64) :
    CallState i base s (called i s) := by
  let args := arguments i s pc live
  have direct := directPath i c pc text live stack
  have effect : called i s =
      ((run (argumentCode i) s).push .q ((run (argumentCode i) s).rip + 5#64)).setRip
        ((run (argumentCode i) s).rip + 5#64 + displacement i) :=
    direct_call _ _ args.live (callPlacement i c pc text live stack).canonical
  have reg (r : GPR) (other : r ≠ .rsp) :
      (called i s).regs.get r = (run (argumentCode i) s).regs.get r := by
    rw [effect]
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne, Ne.symm other]
  refine ⟨(reg _ (by decide)).trans args.left, (reg _ (by decide)).trans args.right,
    (reg _ (by decide)).trans args.destination, ?_,
    (reg _ (by decide)).trans args.out, direct.pc.trans (callTarget i pc live), ?_, direct.live, ?_⟩
  · rw [direct.stack, args.stack]
  · rw [direct.returnWord, argumentPC i pc live, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [effect]
    change ((run (argumentCode i) s).mem.writeSize .q ((run (argumentCode i) s).regs.get .rsp - 8#64)
      ((run (argumentCode i) s).rip + 5#64)) = _
    rw [args.memory, args.stack, argumentPC i pc live, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.Ed25519.PointAdd.X86_64
