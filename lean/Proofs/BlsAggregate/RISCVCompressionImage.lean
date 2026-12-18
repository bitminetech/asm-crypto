import Proofs.BlsAggregate.RISCVParserImage

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.BlsG2Compress (riscvReturnFetchSuffix)
open Crypto.BlsG2Compress.RISCV64 (codeMember constantsMember codeArea AffineConstants frame scope input)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def compressionShared (base x : Addr) := ∃ t : CPU, t.pc = base ∧
  (codeMember base t x ∨ constantsMember base t x)

structure CompressionTables (base : Addr) (cpu : CPU) : Prop where
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : BlsG2Compress.RISCV64.Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : BlsG2Compress.RISCV64.Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : BlsG2Compress.RISCV64.Image, (i.address base cpu).toNat % 2 = 0
  readConstants : ∀ p, constantsMember base cpu p → cpu.mem.canRead p 1 = true
  affineConstants : AffineConstants base cpu
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength BlsG2Compress.riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

structure CompressionImage (base : Addr) (o : CPU) : Prop where
  away : ∀ x, compressionShared base x → ¬(layoutAt o).area.Contains x
  outside : ∀ x, compressionShared base x → ¬(output o).Contains x
  tables : ∀ t, AtImage base (compressionShared base) o t → CompressionTables base t

structure RAM (o : CPU) : Prop where
  stack : ∀ x, (layoutAt o).area.Contains x → RAMWindow x 1
  outputRAM : ∀ x, (output o).Contains x → RAMWindow x 1

theorem ram_of_bytes (r : Region) (valid : r.Valid) (pos : 0 < r.bytes)
    (bound : ∀ p, r.Contains p → RAMWindow p 1) : RAMWindow r.base r.bytes := by
  have first := bound _ (caller_region_contains_offset _ valid 0 pos)
  have last := bound _ (caller_region_contains_offset _ valid (r.bytes - 1) (by omega))
  have width : r.base.toNat + r.bytes ≤ 2^64 := valid
  simp only [RAMWindow, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat] at first last
  rw [Nat.mod_eq_of_lt (show r.bytes - 1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + (r.bytes - 1) < 2^64 by omega)] at last
  unfold RAMWindow
  omega

theorem Rights.encoding (a : Rights o) (img : CompressionImage (Child.compress.receiver o.pc) o)
    (ram : RAM o) (rs : Reached o s) (r : Encoding o p s) :
    ∃ c : BlsG2Compress.RISCV64.Caller (Child.compress.receiver o.pc), c.cpu = s := by
  let base := Child.compress.receiver o.pc
  have g := a.placed.good
  have c := img.tables s (a.image img.away rs r.entry r.stack r.acc.stable)
  have src : input s = (layoutAt o).buffer (side (header o).count) := by
    rw [input,r.source,Stack.buffer_eq]
  have dst : BlsG2Compress.RISCV64.output s = output o := by
    rw [BlsG2Compress.RISCV64.output,r.dest];rfl
  have sv : (input s).Valid := by rw [src];exact g.buffer_valid _
  have dv : (BlsG2Compress.RISCV64.output s).Valid := by rw [dst];exact a.placed.dest
  have sub := a.child (n := 1968) (by decide)
  have fv : (frame s).Valid := by rw [frame,r.stack];exact sub.1
  have source x (h : (input s).Contains x) := g.buffer_inside (side (header o).count) x (src ▸ h)
  have inside x (h : (frame s).Contains x) : (layoutAt o).area.Contains x := by
    rw [frame,r.stack] at h
    exact sub.2.1 x h
  have out x (h : (BlsG2Compress.RISCV64.output s).Contains x) : (output o).Contains x := dst ▸ h
  have away x (h : (scope base s).exclusive x) (shared : compressionShared base x) : False := by
    rcases h with ho|hf
    · exact img.outside x shared (out _ ho)
    · exact img.away x shared (inside _ hf)
  refine ⟨{
    cpu := s, atEntry := r.entry
    alignedReturn := by rw [r.link];exact a.linkAt 230 (by decide)
    alignedStack := by rw [r.stack];exact a.stack
    stackAvailable := by rw [r.stack];exact Nat.le_trans (by decide : 1968 ≤ 2624) g.child_room
    stackRAM := ram_of_bytes _ fv (by change 0 < 1968;decide) (fun x h => ram.stack x (inside x h))
    inputWindow := ⟨sv,by rw [input,r.source];exact a.buffer _,
      ram_of_bytes _ sv (by change 0 < 288;decide) (fun x h => ram.stack x (a.inside _ (source _ h)))⟩
    outputWindow := ⟨dv,by rw [dst];exact a.placed.outputAligned,
      ram_of_bytes _ dv (by change 0 < 96;decide) (fun x h => ram.outputRAM x (out _ h))⟩
    disjoint := fun x h => a.placed.outStack x ⟨out _ h.2,a.inside _ (source _ h.1)⟩
    stackInput := ?_
    stackOutput := fun x h => a.placed.outStack x ⟨out _ h.2,inside _ h.1⟩
    noCodeWrite := fun x h z => away x h ⟨s,r.entry,.inl z⟩
    noConstantWrite := fun x h z => away x h ⟨s,r.entry,.inr z⟩
    readInput := fun x h => rs.read (a.stackRead x (a.inside _ (source _ h)))
    readOutput := fun x h => rs.read (a.outputRead x (out _ h))
    writeOutput := fun x h => rs.write (a.outputWrite x (out _ h))
    readFrame := fun x h => rs.read (a.stackRead x (inside _ h))
    writeFrame := fun x h => rs.write (a.stackWrite x (inside _ h))
    canonical := by rw [compressedPoint,r.source];exact exact_point r.acc.value
    validCode := c.validCode
    loaded := c.loaded
    placement := c.placement
    codeAligned := c.codeAligned
    readConstants := c.readConstants
    affineConstants := c.affineConstants
    fetchSuffix := c.fetchSuffix
  },rfl⟩
  rw [frame,r.stack]
  exact fun x h => sub.2.2 x ⟨h.1,source _ h.2⟩

#print axioms ram_of_bytes
#print axioms Rights.encoding

end Crypto.BlsAggregate.RISCV64
