import Proofs.P256ECDH.X86Start
import Proofs.P256PointLoad.X86Equal
namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (Readable Writable view_cells)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000


open Crypto.P256.PointLoad (primeWords oneWords encodingWords coefficientWords)
open Crypto.P256.PointLoad.X86_64 (Resources inputAt outputAt tableAt stackAt returnAt field_read_view)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
structure LoaderTable (base : Val) (s : Cpu) : Prop where
  peerAligned : (peerInput s).base.toNat % 8 = 0
  tableAligned : (constants base).base.toNat % 8 = 0
  codeValid : ∀ i : PointLoad.X86_64.Image, (i.region (loadBase base)).Valid
  loadSeparate : ∀ i : PointLoad.X86_64.Image, (frame s).Disjoint (i.region (loadBase base))
  prime : readLimbs s.mem (constants base).base = primeWords
  inverse : s.mem.readSize .q ((constants base).base + 32#64) = 1#64
  one : readLimbs s.mem ((constants base).base + 40#64) = oneWords
  encoding : readLimbs s.mem ((constants base).base + 72#64) = encodingWords
  coefficient : readLimbs s.mem ((constants base).base + 272#64) = coefficientWords

theorem load_regions {base : Val} {s u : Cpu} (e : LoadStarted base s u) :
    stackAt u = regionSlice (frame s) 672 240 ∧
    returnAt u = regionSlice (frame s) 912 8 ∧
    outputAt u = regionSlice (frame s) 952 96 ∧
    inputAt u = peerInput s ∧ tableAt (loadBase base) = regionSlice (constants base) 0 304 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply congrArg (fun p => (⟨p,240⟩ : Region))
    change u.regs.get .rsp - 240#64 = s.regs.get .rsp - 1264#64 + 672#64
    rw [e.stack]; bv_omega
  · apply congrArg (fun p => (⟨p,8⟩ : Region))
    change u.regs.get .rsp = s.regs.get .rsp - 1264#64 + 912#64
    rw [e.stack]; bv_omega
  · apply congrArg (fun p => (⟨p,96⟩ : Region))
    change u.regs.get .rsi = s.regs.get .rsp - 1264#64 + 952#64
    rw [e.target]; bv_omega
  · exact congrArg (fun p => (⟨p,65⟩ : Region)) e.peer
  · change (⟨base + 3680#64 + 5432#64,304⟩ : Region) = ⟨base + 9112#64 + 0#64,304⟩
    rw [BitVec.add_zero,BitVec.add_assoc]; rfl

theorem start_preserved {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (e : LoadStarted base s u) (p : Val) (away : ¬(regionSlice (frame s) 912 8).Contains p) :
    (byteView u.mem).cells p = (byteView (framed s).mem).cells p := by
  have v := regionSlice_valid _ 912 8 c.stackWrite.valid (by change 920 ≤ 1264; decide)
  have dist := caller_outside_delta _ v p away
  have addr : s.regs.get .rsp - 352#64 = (frame s).base + 912#64 := by
    change _ = s.regs.get .rsp - 1264#64 + 912#64
    bv_omega
  rw [e.memory,addr,byteView_write64]
  exact write64_cells_outside _ _ _ _ dist

theorem start_outside {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (e : LoadStarted base s u) (p : Val) (away : ¬(frame s).Contains p) :
    (byteView u.mem).cells p = (byteView s.mem).cells p :=
  (start_preserved c e p (fun h => away (regionSlice_inside _ 912 8 c.stackRead.valid
    (by change 920 ≤ 1264; decide) p h))).trans (view_cells _ _ p (framed_outside c p away))

theorem resources {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s)
    (place : Placement base a s) (lit : LoaderTable base s) :
    ∃ r : Resources (loadBase base), r.cpu = loadStart s ∧ r.authority = a := by
  have run := start_replay c
  have e := load_started c place
  generalize loadStart s = u at run e ⊢
  obtain ⟨fr,ret,dst,src,tbl⟩ := load_regions e
  have f : 672 + 240 ≤ (frame s).bytes := by change 912 ≤ 1264; decide
  have r : 912 + 8 ≤ (frame s).bytes := by change 920 ≤ 1264; decide
  have d : 952 + 96 ≤ (frame s).bytes := by change 1048 ≤ 1264; decide
  have t : 0 + 304 ≤ (constants base).bytes := by change 304 ≤ 336; decide
  have tabBase : (tableAt (loadBase base)).base = (constants base).base := by
    rw [tbl]; exact BitVec.add_zero _
  have held q (h : (constants base).Contains q) :=
    start_outside c e q (fun near => c.frameTable q ⟨near,h⟩)
  have same (off : Nat) (fit : off + 32 ≤ 336) :=
    read_limbs_on c.tableRead.valid held off fit
  have prime := same 0 (by decide)
  simp only [BitVec.add_zero] at prime
  have inv := read_word_on c.tableRead.valid held 32 (by change 40 ≤ 336; decide)
  refine ⟨{ cpu := u
            authority := a
            entry := e.pc
            live := e.live
            code := ?_
            executable := fun i => ⟨(c.executable (.load i)).code,(c.executable (.load i)).separate⟩
            codeValid := lit.codeValid
            stackAvailable := ?_
            stackAligned := ?_
            inputAligned := by rw [src]; exact lit.peerAligned
            outputAligned := ?_
            tableAligned := by rw [tabBase]; exact lit.tableAligned
            returnCanonical := by rw [e.link]; exact place.canonicalCode 39 (by decide)
            stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) d
            separated := ?_
            readInput := by rw [src]; exact c.peerRead
            readOutput := by rw [dst]; exact read_slice c.stackRead _ _ d
            readStack := by rw [fr]; exact read_slice c.stackRead _ _ f
            readReturn := by rw [ret]; exact read_slice c.stackRead _ _ r
            readConstants := by rw [tbl]; exact read_slice c.tableRead _ _ t
            writeOutput := by rw [dst]; exact write_slice c.stackWrite _ _ d
            writeStack := by rw [fr]; exact write_slice c.stackWrite _ _ f
            prime := by rw [tabBase,field_read_view,prime,← field_read_view]; exact lit.prime
            inverse := by rw [tabBase,byteView_read64,inv,← byteView_read64]; exact lit.inverse
            one := by rw [tabBase,field_read_view,same 40 (by decide),← field_read_view]; exact lit.one
            encoding := by rw [tabBase,field_read_view,same 72 (by decide),← field_read_view]; exact lit.encoding
            coefficient := by rw [tabBase,field_read_view,same 272 (by decide),← field_read_view]; exact lit.coefficient
            },rfl,rfl⟩
  · intro i
    have rights := c.executable (.load i)
    exact run.keeps_code ⟨rights.code,rights.separate⟩ (c.code (.load i))
  · rw [e.stack,BitVec.toNat_sub]
    have := place.stackAvailable
    change 240 ≤ (2^64 - 352 + (s.regs.get .rsp).toNat) % 2^64
    omega
  · rw [e.stack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,place.aligned]
    decide
  · change (u.regs.get .rsi).toNat % 8 = 0
    rw [e.target,BitVec.toNat_add,BitVec.toNat_sub]
    have := place.aligned
    change ((2^64 - 344 + (s.regs.get .rsp).toNat) % 2^64 + 32) % 2^64 % 8 = 0
    omega
  · intro p exclusive shared
    change (outputAt _).Contains _ ∨ (stackAt _).Contains _ at exclusive
    rw [dst,fr] at exclusive
    have inside := exclusive.elim (regionSlice_inside _ _ _ c.stackRead.valid d p)
      (regionSlice_inside _ _ _ c.stackRead.valid f p)
    rcases shared with ⟨i,h⟩|h|h|h
    · exact lit.loadSeparate i p ⟨inside,h⟩
    · rw [tbl] at h
      exact c.frameTable p ⟨inside,regionSlice_inside _ _ _ c.tableRead.valid t p h⟩
    · rw [src] at h
      exact c.framePeer p ⟨inside,h⟩
    · rw [ret] at h
      rcases exclusive with near|near
      · exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) d p ⟨h,near⟩
      · exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) r p ⟨near,h⟩

end Crypto.P256.ECDH.X86_64
