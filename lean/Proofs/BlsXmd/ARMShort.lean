import Proofs.BlsXmd.ARMSeal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

def shortLog (p : Plan c) (dst : Input p p.dst) :=
  let pc := addr c.base 164
  [⟨pc,pc+4,p.sp,p.sp,[]⟩,⟨pc+4,pc+8,p.sp,p.sp,[]⟩] ++
  copyEvents (addr c.base 172) p.sp dst.ptr (addr p.work.base 72) p.dst.size p.dst.size

theorem TagStart.short (r : TagStart p msg dst s) (small : p.dst.size ≤ 255)
    (loaded : (c.code .worker).CodeLoaded s.mem) :
    ∃ t, c.Local s (shortLog p dst) t ∧ Frame p s t ∧ TagReady p msg t := by
  have g := r.stable
  have pc := r.pc
  rw [Plan.tagPC,if_pos small] at pc
  let mid := shortState s
  have st : Stable p mid := ⟨g.stack,g.live,g.len,g.work,g.output,g.data,g.rights⟩
  have step := c.fragment (tag_exact c.image).2.2.1 pc loaded st.live (short_step s) (short_events s)
  have plain : Plain s mid := ⟨rfl,rfl,rfl,rfl⟩
  have cursor : mid.pc = addr c.base 172 := by
    change s.pc + 8 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  have dest : mid.readReg64 .x10 = addr p.work.base 72 := by
    change s.readReg64 .x22 + 64 = _
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have src : mid.readReg64 .x24 = dst.ptr := r.src
  have size := p.bound
  have fit : 72+p.dst.size ≤ p.work.bytes := by omega
  have args := dst.copy st true src dest r.size fit
  obtain ⟨path,prev⟩ := c.copy .short args cursor (step.keeps_code loaded) st.live
  let out := copied true mid p.dst.size
  change Prefix true mid out p.dst.size p.dst.size at prev
  have w := prev.frame
  rw [dest] at w
  have intro : Intro p msg mid := ⟨st,r.output,r.register,r.message⟩
  have data : dst.Encoded mid := r.data
  have copiedTag := data.copied (dst := true) src prev
  have eq : tag p.dst = p.dst := by rw [tag,if_neg (by omega)]
  have log : shortEvents s ++ copyLog CopySite.short.tag mid p.dst.size = shortLog p dst := by
    simp only [shortEvents,copyLog,CopySite.tag,source,if_true,pc,g.stack,cursor,st.stack,src,dest]
    rfl
  rw [dest] at copiedTag
  rw [← log]
  refine ⟨out,step.append path,plain.unchanged (p := p) rfl |>.trans
    ((copy_plain true mid _).work w fit),
    intro.store (st.copied prev) (prev.other .x19 (by decide) (by decide) (by decide) (by decide))
      w fit,?_,?_,?_⟩
  · rw [prev.finish,cursor,addr,BitVec.add_assoc];rfl
  · rw [eq,prev.other .x25 (by decide) (by decide) (by decide) (by decide)]
    exact r.size
  · rw [eq];exact copiedTag

theorem short_length (p : Plan c) (dst : Input p p.dst) :
    (shortLog p dst).length = 3+4*p.dst.size := by
  unfold shortLog
  rw [List.length_append,event_count]
  change 2+(1+4*p.dst.size) = _
  omega

#print axioms TagStart.short
#print axioms short_length

end Crypto.BlsXmd.ARM64
