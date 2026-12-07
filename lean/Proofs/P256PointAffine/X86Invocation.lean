import Proofs.P256PointAffine.X86SavedFrame
import Proofs.P256PointAffine.X86PowerInvocation
import Proofs.Poly1305.X86MacStart

namespace Crypto.P256.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append push_grants storeImmediate store_immediate_effect)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (Readable Writable)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def inputBuffer (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def outputBuffer (s : Cpu) : Region := ⟨s.regs.get .rdi, 64⟩
def stackBuffer (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 304
def returnBuffer (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def modulusTable (base : Val) : Region := ⟨base + 0x628#64, 72⟩
def exponentTable (base : Val) : Region := ⟨base + 0x758#64, 32⟩
def zArea (s : Cpu) : Region := regionSlice (inputBuffer s) 64 32

structure Invocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackAvailable : 304 ≤ (s.regs.get .rsp).toNat
  stackAlignment : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (s.mem.readSize .q (returnBuffer s).base) = true
  powerCanonical : X86.canonical (powerBase base) = true
  powerReturnCanonical : X86.canonical (base + 85#64) = true
  input : Readable (inputBuffer s) a
  output : Writable (outputBuffer s) a
  outputRead : Readable (outputBuffer s) a
  stackRead : Readable (stackBuffer s) a
  stackWrite : Writable (stackBuffer s) a
  returns : Readable (returnBuffer s) a
  table : Readable (modulusTable base) a
  exp : Readable (exponentTable base) a
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  stackReturn : (stackBuffer s).Disjoint (returnBuffer s)
  outputReturn : (outputBuffer s).Disjoint (returnBuffer s)
  outputTable : (outputBuffer s).Disjoint (modulusTable base)
  outputExponent : (outputBuffer s).Disjoint (exponentTable base)
  orderedReads : (regionSlice (outputBuffer s) 0 32).Disjoint (regionSlice (inputBuffer s) 32 32)
  code : ∀ r : Image, loaded r.bytes (r.address base) s
  access : ∀ r : Image, CodeAuthority r.bytes (r.address base) a
  powerCodeValid : (Crypto.P256.ModPow.X86_64.codeRegion (powerBase base)).Valid
  multiplyCodeValid : (Crypto.P256.ModPow.X86_64.childCodeRegion (powerBase base)).Valid
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.readSize .q ((modulusTable base).base + 32#64)).toNat = 1
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = PointAffine.exponent
  canonical : ∀ i : Fin 3, (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value < prime

theorem Invocation.open_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a (enter ++ savePointers) s := by
  rw [data_grants_append, enter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have address : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stackBuffer s).base + BitVec.ofNat 64 (296 - i + j) := by
      change _ = s.regs.get .rsp - 304#64 + BitVec.ofNat 64 (296 - i + j)
      have offset : 296 - i + (i + 8) = 304 := by omega
      have word := congrArg (BitVec.ofNat 64) offset
      rw [BitVec.ofNat_add] at word
      have baseEquiv : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) =
          s.regs.get .rsp - 304#64 + BitVec.ofNat 64 (296 - i) := by
        calc
          s.regs.get .rsp - BitVec.ofNat 64 (i + 8) =
              s.regs.get .rsp - 304#64 + (304#64 - BitVec.ofNat 64 (i + 8)) := by bv_omega
          _ = s.regs.get .rsp - 304#64 + BitVec.ofNat 64 (296 - i) := by
            rw [← show BitVec.ofNat 64 304 = 304#64 from rfl, ← word, BitVec.add_sub_cancel]
      rw [baseEquiv, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact c.stackWrite.write _ (caller_region_contains_offset _ c.stackWrite.extent _ (by
      change 296 - i + j < 304
      omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem stores_grants (a : Authority) (t : Cpu) (stores : List (Val × Val))
    (live : t.ms = none)
    (fits : ∀ word ∈ stores, ∀ p, DataByte ⟨true, t.regs.get .rsp + word.1, 8⟩ p →
      X86.canonical p = true ∧ a.writable p) :
    DataGrants a (stores.map fun (offset, word) => storeImmediate .rsp offset word 9) t := by
  induction stores generalizing t with
  | nil => trivial
  | cons store tail ih =>
    obtain ⟨offset, word⟩ := store
    have observed : Crypto.Poly1305.X86_64.localAccesses t (storeImmediate .rsp offset word 9) =
        some [⟨true, t.regs.get .rsp + offset, 8⟩] := by
      simp [storeImmediate, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, BitVec.add_comm]
    refine ⟨⟨[⟨true, t.regs.get .rsp + offset, 8⟩], observed, ?_⟩, ?_⟩
    · intro access seen p hit
      obtain rfl := List.mem_singleton.mp seen
      exact fits (offset, word) List.mem_cons_self p hit
    · rw [store_immediate_effect _ _ _ _ _ live]
      exact ih _ live (fun entry h p hit => fits entry (List.mem_cons_of_mem _ h) p hit)

theorem Invocation.seed_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a initializeOne (openFrame s) := by
  have code : initializeOne = ([(32, 1), (40, 0), (48, 0), (56, 0)] : List (Val × Val)).map
    (fun (offset, word) => storeImmediate .rsp offset word 9) := by decide +kernel
  rw [code]
  apply stores_grants a (openFrame s) _ (open_frame_effect s c.live).live
  intro word present p possible
  obtain ⟨j, hj, rfl⟩ := possible
  change j < 8 at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  have sp := (open_frame_effect s c.live).stack
  have src (off k : Nat) (h : k + 8 ≤ 304) (shift : -120#64 + BitVec.ofNat 64 off = -304#64 + BitVec.ofNat 64 k) :
      X86.canonical (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
        a.writable (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    have allowed := c.stackWrite.write _ (caller_region_contains_offset _ c.stackWrite.extent (k + j)
      (by change k + j < 304; omega))
    change _ ∧ _ at allowed
    have address : s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        (stackBuffer s).base + BitVec.ofNat 64 (k + j) := by
      simp only [stackBuffer, stackRegion, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
      have direct := congrArg (fun p => s.regs.get .rsp + p + BitVec.ofNat 64 j) shift
      simpa only [BitVec.add_assoc] using direct
    rwa [address]
  rcases present with rfl | rfl | rfl | rfl
  · rw [sp]; exact src 32 216 (by decide) rfl
  · rw [sp]; exact src 40 224 (by decide) rfl
  · rw [sp]; exact src 48 232 (by decide) rfl
  · rw [sp]; exact src 56 240 (by decide) rfl

def powerEntry (s : Cpu) : Cpu := enteredPower (seedFrame (openFrame s))

def entryEvents (s : Cpu) : List Event :=
  (parentTrace (enter ++ savePointers) s ++ parentTrace initializeOne (openFrame s)) ++
    powerEntryEvents (seedFrame (openFrame s))

theorem Invocation.enter_power {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s (entryEvents s) (powerEntry s) ∧
      Opened s (openFrame s) ∧ Seeded (openFrame s) (seedFrame (openFrame s)) ∧
      PowerEntry base (seedFrame (openFrame s)) (powerEntry s) := by
  have opened := open_frame_effect s c.live
  have seeded := seed_frame_effect (openFrame s) opened.live
  have code : loaded image base s := c.code .parent
  have rights : CodeAuthority image base a := c.access .parent
  obtain ⟨_, first⟩ := path_replay frame_checked.1 (by simpa using c.pc) code ⟨rights.code, rights.separate⟩ c.open_grants opened.live
  have before := parent_linked first
  have seedPC : (openFrame s).rip = base + BitVec.ofNat 64 27 := by rw [opened.pc, c.pc]
  obtain ⟨_, seed⟩ := path_replay frame_checked.2.1 seedPC (before.keeps_code rights code) ⟨rights.code, rights.separate⟩
    c.seed_grants (seeded.live.trans opened.live)
  have path := before.append (parent_linked seed)
  have argsPC : (seedFrame (openFrame s)).rip = base + 63#64 := by
    rw [seeded.pc, seedPC, BitVec.add_assoc]
    rfl
  have slot : ∀ p, DataByte ⟨true, (seedFrame (openFrame s)).regs.get .rsp - 8#64, 8⟩ p →
      X86.canonical p = true ∧ a.writable p := by
    rintro _ ⟨i, inside, rfl⟩
    rw [seeded.registers, opened.stack]
    have h : s.regs.get .rsp - 120#64 - 8#64 + BitVec.ofNat 64 i =
        (stackBuffer s).base + BitVec.ofNat 64 (176 + i) := by
      simp [stackBuffer, stackRegion, BitVec.ofNat_add]
      bv_omega
    rw [h]
    exact c.stackWrite.write _ (caller_region_contains_offset _ c.stackWrite.extent _ (by
      change i < 8 at inside
      change 176 + i < 304
      omega))
  obtain ⟨jump, details⟩ := PointAffine.X86_64.enter_power (seedFrame (openFrame s)) argsPC
    (seeded.live.trans opened.live) c.powerCanonical (path.keeps_code rights code) rights slot
  have full := path.append jump
  rw [parent_trace_exact first, parent_trace_exact seed] at full
  exact ⟨full, opened, seeded, details⟩

end Crypto.P256.PointAffine.X86_64
