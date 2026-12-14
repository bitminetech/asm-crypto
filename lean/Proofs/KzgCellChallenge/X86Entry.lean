import Proofs.KzgCellChallenge.X86GuardPath
import Proofs.KzgCellChallenge.X86Full

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

namespace Crypto.Kzg.CellChallenge.X86_64.Guard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Qualified (checkOps shortOps required guard_effect)

@[irreducible] def guarded (s : Cpu) := X86.run checkOps s

structure Entry (base : Val) where
  cpu : Cpu
  args : Inputs
  request : args.Layout
  authority : Authority
  requestAddress : cpu.regs.get .rdi = request.base
  encoded : EncodedRequest (byteView cpu.mem) args request
  bounded : 48 + 48 * args.commitments.size + 2112 * args.entries.size < 2 ^ 61
  extent : Nat
  accessible : (⟨cpu.regs.get .rsi, extent⟩ : Region).Valid
  header : 8 ≤ extent
  headerValue : (cpu.mem.readSize .q (cpu.regs.get .rsi)).toNat = extent
  pc : cpu.rip = base
  aligned : base.toNat % 16 = 0
  target : canonical (cpu.rip + 64#64) = true
  live : cpu.ms = none
  direction : cpu.flags.df = false
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  code : loaded prefixBytes base cpu
  text : CodeAuthority prefixBytes base authority
  commitments : Read authority (cpu.regs.get .rdi)
  entries : Read authority (cpu.regs.get .rdi + 16#64)
  capacity : Read authority (cpu.regs.get .rsi)
  linkage : Read authority (cpu.regs.get .rsp)

variable {base : Val} {image : Image}

def Entry.need (c : Entry base) := scratchBytes c.args.commitments.size c.args.entries.size

theorem Entry.threshold (c : Entry base) : (required c.cpu).toNat = c.need := by
  have m : (byteView c.cpu.mem).read64 (c.request.base + 0#64) =
      BitVec.ofNat 64 c.args.commitments.size := c.encoded.header 0
  have n : (byteView c.cpu.mem).read64 (c.request.base + 16#64) =
      BitVec.ofNat 64 c.args.entries.size := c.encoded.header 2
  rw [BitVec.add_zero, ← byteView_read64] at m
  rw [← byteView_read64] at n
  rw [required, c.requestAddress, m, n]
  exact scratch_exact _ _ c.bounded

def Entry.head (c : Entry base) := eventsFor checkOps c.cpu

theorem Entry.ready (c : Entry base) : Qualified.Ready c.cpu (guarded c.cpu) := by
  unfold guarded; exact Qualified.guard_effect _ c.live c.target

theorem Entry.prefix (c : Entry base) :
    LinkedReplay (prefixFamily base) c.authority c.cpu c.head (guarded c.cpu) ∧ c.head.length = 13 := by
  have ready := prefix_ready c.text c.pc c.live c.commitments c.entries c.capacity
  obtain ⟨_, path, count, rfl⟩ := replay_sequence sites.1 (by simpa using c.pc) c.text c.code ready
  unfold guarded
  exact ⟨path, count⟩

def entryRegions (image : Image) (base : Val) (s : Cpu) : List Region :=
  let b := base + 64#64
  let d := digestBase image b
  [⟨b - 64#64, 64⟩, ⟨s.regs.get .rsi + 8#64 - 8#64, 8⟩, returnSlot s,
    domainRegion b, Crypto.Kzg.FrFromDigest.X86_64.radixRegion d,
    Crypto.Kzg.FrFromDigest.X86_64.constantsRegion d] ++ executableRegions image b

def entryScope (image : Image) (base : Val) (c : Entry base) :=
  scope c.request (entryRegions image base c.cpu) (c.cpu.regs.get .rdx)
    (c.cpu.regs.get .rsi + 8#64) (frame c.cpu)

structure Enough (image : Image) (base : Val) extends Entry base where
  sufficient : toEntry.need ≤ extent
  availableStack : 568 ≤ (cpu.regs.get .rsp).toNat
  geometry : Geometry args request (entryRegions image base cpu) (cpu.regs.get .rdx)
    (cpu.regs.get .rsi + 8#64) (frame cpu)
  linkageSeparate : (returnSlot cpu).Disjoint (frame cpu)
  canonicalData : ∀ p, (entryScope image base toEntry).protected p → canonical p = true
  grants : ScopedAuthority (entryScope image base toEntry) authority
  readable : ∀ p, (entryScope image base toEntry).protected p → authority.readable p
  writable : ∀ p, (entryScope image base toEntry).exclusive p → authority.writable p
  executable : ∀ r ∈ executableRegions image (base + 64#64), ∀ p, r.Contains p → authority.executable p
  executableReadonly : ∀ p, authority.executable p → ¬authority.writable p
  bodyCode : loaded (chunks image) (base + 64#64) cpu
  loadedRoutine : (routine image).Loaded (base + 64#64) cpu.mem.read
  hashLoaded : HashLoaded image (base + 64#64) cpu
  domainLow : cpu.mem.readSize .q (domainRegion (base + 64#64)).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.readSize .q ((domainRegion (base + 64#64)).base + 8#64) = 0x5f31565f5f484354#64
  digestImage : Digest.Loaded (callTarget image (base + 64#64) false) cpu
  radixAlign : (Crypto.Kzg.FrFromDigest.X86_64.radixRegion (callTarget image (base + 64#64) false)).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrFromDigest.X86_64.constantsRegion (callTarget image (base + 64#64) false)).base.toNat % 8 = 0

def Enough.body (c : Enough image base) : FullInvocation image (base + 64#64) := by
  have h := c.ready
  have large : (required c.cpu).toNat ≤ (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi)).toNat := by
    rw [c.threshold, c.headerValue]; exact c.sufficient
  have sf : frame (guarded c.cpu) = frame c.cpu := by unfold frame; rw [h.stack]
  have link : returnSlot (guarded c.cpu) = returnSlot c.cpu := by unfold returnSlot; rw [h.stack]
  have cr : codeRegions image (base + 64#64) (guarded c.cpu) = entryRegions image base c.cpu := by
    unfold codeRegions; rw [h.work, link]; rfl
  refine { cpu := guarded c.cpu, authority := c.authority, args := c.args, request := c.request
           requestAddress := h.request.trans c.requestAddress
           encoded := ?_, pc := ?_, baseAligned := ?_, live := h.live, direction := h.direction.trans c.direction
           stackAligned := ?_, availableStack := ?_, returnCanonical := ?_, geometry := ?_, linkageSeparate := ?_
           canonicalData := ?_, grants := ?_, readable := ?_, writable := ?_, executable := c.executable
           executableReadonly := c.executableReadonly, loaded := ?_, loadedRoutine := ?_, hashLoaded := ?_
           domainLow := ?_, domainHigh := ?_, digestImage := ?_, radixAlign := c.radixAlign, poolAlign := c.poolAlign }
  · rw [h.memory]; exact c.encoded
  · rw [h.pc, if_pos large, c.pc]
  · have := c.aligned; rw [BitVec.toNat_add, show (64#64).toNat = 64 from rfl]; omega
  · rw [h.stack]; exact c.stackAligned
  · rw [h.stack]; exact c.availableStack
  · rw [h.memory, h.stack]; exact c.returnCanonical
  · rw [cr, h.result, h.work, sf]; exact c.geometry
  · rw [link, sf]; exact c.linkageSeparate
  · rw [cr, h.result, h.work, sf]; exact c.canonicalData
  · rw [cr, h.result, h.work, sf]; exact c.grants
  · rw [cr, h.result, h.work, sf]; exact c.readable
  · rw [cr, h.result, h.work, sf]; exact c.writable
  · unfold loaded; rw [h.memory]; exact c.bodyCode
  · rw [h.memory]; exact c.loadedRoutine
  · unfold HashLoaded; rw [h.memory]; exact c.hashLoaded
  · rw [h.memory]; exact c.domainLow
  · rw [h.memory]; exact c.domainHigh
  · constructor
    · unfold loaded; rw [h.memory]; exact c.digestImage.code
    · unfold Crypto.Kzg.FrMul.X86_64.loaded; rw [h.memory]; exact c.digestImage.multiply
    · rw [h.memory]; exact c.digestImage.radix
    · unfold Crypto.Kzg.FrMul.X86_64.correctionConstants Crypto.Kzg.FrMul.X86_64.constantWord
      rw [h.memory]; exact c.digestImage.modulus
    · unfold Crypto.Kzg.FrMul.X86_64.constantWord; rw [h.memory]; exact c.digestImage.inverse

#print axioms Enough.body
end Crypto.Kzg.CellChallenge.X86_64.Guard
