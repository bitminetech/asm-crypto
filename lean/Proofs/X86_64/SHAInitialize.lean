import Proofs.X86_64.SHADigest
import Proofs.X86_64.SHAOperandTrace

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256

private def ripLoad (r : XmmReg) (disp : Val) (len : Nat) : Instr :=
  ⟨.vload .dqa r {ripRel := true, disp := disp}, len⟩

private def ivLo : BitVec 128 :=
  shaPack Spec.initial.d Spec.initial.c Spec.initial.b Spec.initial.a

private def ivHi : BitVec 128 :=
  shaPack Spec.initial.h Spec.initial.g Spec.initial.f Spec.initial.e

private def ivPacked : List Instr :=
  [⟨.vmov .dqa .x7 .x1, 4⟩,
   ⟨.vbin .unpcklq .x1 .x2, 4⟩, ⟨.vbin .unpckhq .x2 .x7, 4⟩,
   ⟨.vshuf .d .x1 .x1 0x1b, 5⟩, ⟨.vshuf .d .x2 .x2 0xb1, 5⟩]

private def constantAddress : Instr := ⟨.lea .q .rax {ripRel := true, disp := 0x38f}, 7⟩

def readInitialState : List Instr :=
  [ripLoad .x1 0x43d 8, ripLoad .x2 0x445 8] ++ ivPacked ++ [ripLoad .x8 0x306 9, constantAddress]

private theorem initialize_decodes :
    ([0x9b, 0xa3, 0xab, 0xaf, 0xb3, 0xb7, 0xbc, 0xc1, 0xca] : List Nat).mapM (decodeAt image) =
      some readInitialState := by decide +kernel

private theorem iv_load_values (base : Val) (s : Cpu) (loaded : ImageLoaded base s) :
    s.readMem128 (base + 0x4e0) = ivLo ∧ s.readMem128 (base + 0x4f0) = ivHi := by
  have lo : bytes128 (fun i => image[0x4e0 + i]!.toBitVec) = ivLo := by decide +kernel
  have hi : bytes128 (fun i => image[0x4f0 + i]!.toBitVec) = ivHi := by decide +kernel
  have reads (off : Nat) (h : off + 16 ≤ image.size) :
      s.readMem128 (base + BitVec.ofNat 64 off) = bytes128 (fun i => image[off + i]!.toBitVec) := by
    apply read128_bytes
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loaded _ (by omega)
  exact ⟨(reads 0x4e0 (by rw [size_image]; decide)).trans lo,
    (reads 0x4f0 (by rw [size_image])).trans hi⟩

private theorem rip_load_step (s : Cpu) (r : XmmReg) (disp : Val) (len : Nat) (live : s.stopped = false)
    (aligned : aligned16 (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step (ripLoad r disp len) s =
      (s.setXmm r (s.readMem128 (s.rip + BitVec.ofNat 64 len + disp))).advance len := by
  unfold ripLoad X86.step
  rw [live]
  change (if !aligned16 (s.rip + BitVec.ofNat 64 len + disp) then _
    else (s.setXmm r (s.readMem128 (s.rip + BitVec.ofNat 64 len + disp))).advance len) = _
  rw [aligned]
  rfl

private theorem lea_step (s : Cpu) (live : s.stopped = false) :
    X86.step constantAddress s = {s with rip := s.rip + 7, regs := s.regs.set .rax (s.rip + 7 + 0x38f)} := by
  simp [constantAddress, X86.step, live, Ea.offset, Cpu.setRip, Cpu.setReg, Value.writeView]

private theorem ripAlignedAt (base : Val) (off : Nat) (aligned : base.toNat % 16 = 0)
    (offset : off % 16 = 0) : aligned16 (base + BitVec.ofNat 64 off) = true := by
  unfold aligned16
  apply beq_iff_eq.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (base + BitVec.ofNat 64 off).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem ivPacked_frame (s : Cpu) (live : s.stopped = false)
    (first : s.getXmm .x1 = ivLo) (second : s.getXmm .x2 = ivHi) :
    let out := ivPacked.foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
    out.getXmm .x1 = abef Spec.initial ∧ out.getXmm .x2 = cdgh Spec.initial := by
  have lo (cpu : Cpu) (r d : XmmReg) (ok : cpu.stopped = false) :
      X86.step ⟨.vbin .unpcklq d r, 4⟩ cpu =
        (cpu.setXmm d (vbinApply .unpcklq (cpu.getXmm d) (cpu.getXmm r))).advance 4 :=
    unpacks4 cpu d r false ok
  have hi (cpu : Cpu) (r d : XmmReg) (ok : cpu.stopped = false) :
      X86.step ⟨.vbin .unpckhq d r, 4⟩ cpu =
        (cpu.setXmm d (vbinApply .unpckhq (cpu.getXmm d) (cpu.getXmm r))).advance 4 :=
    unpacks4 cpu d r true ok
  simp only [ivPacked, List.foldl_cons, List.foldl_nil, mov_register_step, lo, hi, shuf5, live_write_advance,
    live, Cpu.advance_mem, Cpu.setXmm_mem, Cpu.advance_regs, Cpu.setXmm_regs, xmm_after_advance,
    Cpu.getXmm_setXmm_same, xmm_write_other _ _ _ _ (by decide : XmmReg.x7 ≠ .x1),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x7 ≠ .x2),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x1 ≠ .x2),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x1 ≠ .x7),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x2 ≠ .x1), first, second, true_and]
  decide +kernel

private theorem iv_steps_decode :
    decodeAt image 0x9b = some (ripLoad .x1 0x43d 8) ∧
    decodeAt image 0xa3 = some (ripLoad .x2 0x445 8) ∧
    (straightOffsets 0xab ivPacked).mapM (decodeAt image) = some ivPacked ∧
    decodeAt image 0xc1 = some (ripLoad .x8 0x306 9) ∧
    decodeAt image 0xca = some constantAddress := by decide +kernel

private theorem pc_bias (base pc : Val) (off len target : Nat) (disp : Val)
    (position : pc = base + BitVec.ofNat 64 off)
    (offset : BitVec.ofNat 64 off + (BitVec.ofNat 64 len + disp) = BitVec.ofNat 64 target) :
    pc + BitVec.ofNat 64 len + disp = base + BitVec.ofNat 64 target := by
  rw [position, BitVec.add_assoc, BitVec.add_assoc, offset]

private theorem image_same {base : Val} {s t : Cpu} (loaded : ImageLoaded base s) (same : t.mem = s.mem) :
    ImageLoaded base t := by
  intro off inside
  rw [same]
  exact loaded off inside

set_option maxRecDepth 4096 in
private theorem lea_finish (base : Val) (s : Cpu) (live : s.stopped = false)
    (rip : s.rip = base + 0xca) :
    let out := X86.step constantAddress s
    out.rip = base + 0xd1 ∧ out.stopped = false ∧ out.mem = s.mem ∧
      out.regs = s.regs.set .rax (base + BitVec.ofNat 64 (constantsOffset + 128)) ∧ out.xmm = s.xmm := by
  have eq := lea_step s live
  have pc : s.rip + 7 = base + 0xd1 := by simp [rip, BitVec.add_assoc]
  have pool : s.rip + BitVec.ofNat 64 7 + 0x38f = base + BitVec.ofNat 64 (constantsOffset + 128) :=
    pc_bias base s.rip 0xca 7 (constantsOffset + 128) 0x38f rip (by decide +kernel)
  dsimp only
  rw [eq]
  exact ⟨pc, live, rfl, congrArg (s.regs.set .rax) pool, rfl⟩

/-- The actual RIP-relative IV and shuffle mask loads read the linked image,
and the final LEA establishes the linked constant-pool pointer. -/
theorem init_loaded (base : Val) (s : Cpu) (loaded : ImageLoaded base s) (live : s.stopped = false)
    (rip : s.rip = base + 0x9b) (aligned : base.toNat % 16 = 0)
    (raxAligned : (s.regs.get .rax).toNat % 16 = 0) :
    ∃ out, LoadedSteps base readInitialState s out ∧ out.rip = base + 0xd1 ∧ out.stopped = false ∧
      out.mem = s.mem ∧ out.regs = s.regs.set .rax (base + BitVec.ofNat 64 (constantsOffset + 128)) ∧
      out.getXmm .x1 = abef Spec.initial ∧ out.getXmm .x2 = cdgh Spec.initial ∧ out.getXmm .x8 = shuffleMask := by
  let a := X86.step (ripLoad .x1 0x43d 8) s
  let b := X86.step (ripLoad .x2 0x445 8) a
  let c := ivPacked.foldl (fun cpu instr => X86.step instr cpu) b
  let d := X86.step (ripLoad .x8 0x306 9) c
  obtain ⟨iv0, iv1⟩ := iv_load_values base s loaded
  have aAddr := pc_bias base s.rip 0x9b 8 0x4e0 0x43d rip (by decide +kernel)
  have aAligned : aligned16 (s.rip + BitVec.ofNat 64 8 + 0x43d) = true := by
    rw [aAddr]
    exact ripAlignedAt base 0x4e0 aligned (by decide)
  have aStep : a = (s.setXmm .x1 ivLo).advance 8 := by
    rw [show a = _ from rip_load_step _ _ _ _ live aAligned, aAddr]
    exact congrArg (fun bits => (s.setXmm .x1 bits).advance 8) iv0
  have aPC : a.rip = base + 0xa3 := by simp [aStep, rip, BitVec.add_assoc]
  have aLive : a.stopped = false := by rw [aStep]; exact live
  have aMem : a.mem = s.mem := by rw [aStep]; rfl
  have bAddr := pc_bias base a.rip 0xa3 8 0x4f0 0x445 aPC (by decide +kernel)
  have bAligned : aligned16 (a.rip + BitVec.ofNat 64 8 + 0x445) = true := by
    rw [bAddr]
    exact ripAlignedAt base 0x4f0 aligned (by decide)
  have iv1A : a.readMem128 (base + 0x4f0) = ivHi := by
    simpa only [X86.Cpu.readMem128, X86.Cpu.readMem, aMem] using iv1
  have bStep : b = (a.setXmm .x2 ivHi).advance 8 := by
    rw [show b = _ from rip_load_step _ _ _ _ aLive bAligned, bAddr]
    exact congrArg (fun bits => (a.setXmm .x2 bits).advance 8) iv1A
  have bPC : b.rip = base + 0xab := by simp [bStep, aPC, BitVec.add_assoc]
  have bLive : b.stopped = false := by rw [bStep]; exact aLive
  have bMem : b.mem = s.mem := by rw [bStep]; exact aMem
  have bReg : b.regs = s.regs := by rw [bStep, aStep]; rfl
  have bFirst : b.getXmm .x1 = ivLo := by
    rw [bStep, xmm_after_advance, xmm_write_other _ _ _ _ (by decide : XmmReg.x2 ≠ .x1),
      aStep, xmm_after_advance, Cpu.getXmm_setXmm_same]
  have bSecond : b.getXmm .x2 = ivHi := by rw [bStep, xmm_after_advance, Cpu.getXmm_setXmm_same]
  have lengths : ∀ i ∈ ivPacked, 0 < i.len := by
    intro i member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ivPacked.all (fun i => decide (0 < i.len)) = true by decide +kernel) i member)
  obtain ⟨pcRun, cPC⟩ := runLoaded base ivPacked 0xab b (image_same loaded bMem) bLive
    (by rw [bReg]; exact raxAligned) bPC (by decide +kernel) lengths (by decide +kernel) iv_steps_decode.2.2.1
  have cPC : c.rip = base + 0xc1 := cPC
  obtain ⟨cLive, cMem, cRegs, c1, c2⟩ := ivPacked_frame b bLive bFirst bSecond
  have cMem : c.mem = s.mem := cMem.trans bMem
  have cRegs : c.regs = s.regs := cRegs.trans bReg
  have dAddr := pc_bias base c.rip 0xc1 9 0x3d0 0x306 cPC (by decide +kernel)
  have dAligned : aligned16 (c.rip + BitVec.ofNat 64 9 + 0x306) = true := by
    rw [dAddr]
    exact ripAlignedAt base 0x3d0 aligned (by decide)
  have mask := read_linked_mask base c (image_same loaded cMem)
  have dStep : d = (c.setXmm .x8 shuffleMask).advance 9 := by
    rw [show d = _ from rip_load_step _ _ _ _ cLive dAligned, dAddr]
    exact congrArg (fun bits => (c.setXmm .x8 bits).advance 9) mask
  have dPC : d.rip = base + 0xca := by simp [dStep, cPC, BitVec.add_assoc]
  have dLive : d.stopped = false := by rw [dStep]; exact cLive
  have dMem : d.mem = s.mem := by rw [dStep]; exact cMem
  have dRegs : d.regs = s.regs := by rw [dStep]; exact cRegs
  have ra := loadedOne base s (ripLoad .x1 0x43d 8) 0x9b loaded live rip (by decide) (by decide) iv_steps_decode.1
  have rb := loadedOne base a (ripLoad .x2 0x445 8) 0xa3 (image_same loaded aMem) aLive aPC
    (by decide) (by decide) iv_steps_decode.2.1
  have rd := loadedOne base c (ripLoad .x8 0x306 9) 0xc1 (image_same loaded cMem) cLive cPC
    (by decide) (by decide) iv_steps_decode.2.2.2.1
  have re := loadedOne base d constantAddress 0xca (image_same loaded dMem) dLive dPC
    (by decide) (by decide) iv_steps_decode.2.2.2.2
  obtain ⟨lastPC, lastLive, lastMem, lastRegs, lastXmm⟩ := lea_finish base d dLive dPC
  have d1 : d.getXmm .x1 = abef Spec.initial :=
    (congrArg (fun cpu : Cpu => cpu.getXmm .x1) dStep).trans
      ((xmm_write_other _ _ _ _ (by decide : XmmReg.x8 ≠ .x1)).trans c1)
  have d2 : d.getXmm .x2 = cdgh Spec.initial :=
    (congrArg (fun cpu : Cpu => cpu.getXmm .x2) dStep).trans
      ((xmm_write_other _ _ _ _ (by decide : XmmReg.x8 ≠ .x2)).trans c2)
  have d8 : d.getXmm .x8 = shuffleMask :=
    (congrArg (fun cpu : Cpu => cpu.getXmm .x8) dStep).trans (Cpu.getXmm_setXmm_same c .x8 shuffleMask)
  refine ⟨_, ((ra.append rb).append pcRun).append (rd.append re), lastPC, lastLive, lastMem.trans dMem, ?_, ?_, ?_, ?_⟩
  · exact lastRegs.trans (congrArg (fun regs : Regs => regs.set .rax _) dRegs)
  · exact (congrArg (fun x : Xmms => x.get .x1) lastXmm).trans d1
  · exact (congrArg (fun x : Xmms => x.get .x2) lastXmm).trans d2
  · exact (congrArg (fun x : Xmms => x.get .x8) lastXmm).trans d8

private theorem rip_load_info {base s out events dst disp len off target}
    (run : ObservedSteps base [ripLoad dst disp len] s out events)
    (rip : s.rip = base + BitVec.ofNat 64 off)
    (delta : BitVec.ofNat 64 off + (BitVec.ofNat 64 len + disp) = BitVec.ofNat 64 target)
    (align : base.toNat % 16 = 0) (offAligned : target % 16 = 0)
    (bound : target + 16 ≤ image.size) :
    BoundedAccesses (Span base image.size) (fun _ => False) events ∧
    out.rip = base + BitVec.ofNat 64 (off + len) ∧
    out.stopped = false ∧ out.mem = s.mem ∧ out.regs = s.regs := by
  have addr := pc_bias base s.rip off len target disp rip delta
  have loadAligned : aligned16 (s.rip + BitVec.ofNat 64 len + disp) = true := by
    rw [addr]
    exact ripAlignedAt base target align offAligned
  refine ⟨run.bounded_single ?_,?_⟩
  · intro access member p inside
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j,hj,rfl⟩ := inside
    refine ⟨target+j,by change j < 16 at hj; omega,?_⟩
    change s.rip + BitVec.ofNat 64 len + disp + BitVec.ofNat 64 j = _
    rw [addr, BitVec.ofNat_add, BitVec.add_assoc]
  · cases run with
    | step f t _ terminal =>
      cases terminal
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran, rip_load_step s dst disp len live loadAligned]
      refine ⟨?_,live,rfl,rfl⟩
      change s.rip + BitVec.ofNat 64 len = _
      rw [rip, BitVec.ofNat_add, BitVec.add_assoc]

theorem initial_state_data_footprint {base s out events}
    (run : ObservedSteps base readInitialState s out events)
    (loaded : ImageLoaded base s) (rip : s.rip = base + 0x9b) (aligned : base.toNat % 16 = 0)
    (raxAligned : (s.regs.get .rax).toNat % 16 = 0) :
    BoundedAccesses (Span base image.size) (fun _ => False) events := by
  change ObservedSteps base
    ([ripLoad .x1 0x43d 8] ++ [ripLoad .x2 0x445 8] ++ ivPacked ++ [ripLoad .x8 0x306 9] ++ [constantAddress]) s out events at run
  simp only [List.append_assoc] at run
  obtain ⟨a,sa,more,rfl,left,rest⟩ := run.splitAt
  obtain ⟨b,sb,more,rfl,right,rest⟩ := rest.splitAt
  obtain ⟨c,sc,more,rfl,pack,rest⟩ := rest.splitAt
  obtain ⟨d,sd,se,rfl,shuffle,finish⟩ := rest.splitAt
  obtain ⟨leftRead,aPC,_,aMem,aRegs⟩ :=
    rip_load_info (off := 0x9b) (target := 0x4e0) left rip (by decide +kernel) aligned (by decide) (by decide +kernel)
  obtain ⟨rightRead,bPC,bLive,bMem,bRegs⟩ :=
    rip_load_info (off := 0xa3) (target := 0x4f0) right aPC (by decide +kernel) aligned (by decide) (by decide +kernel)
  have bAligned : (b.regs.get .rax).toNat % 16 = 0 := by rw [bRegs, aRegs]; exact raxAligned
  have bLoaded := image_same loaded (bMem.trans aMem)
  have lengths : ∀ i ∈ ivPacked, 0 < i.len := by
    intro i member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ivPacked.all (fun i => decide (0 < i.len)) = true by decide +kernel) i member)
  obtain ⟨steps,pcEnd⟩ := runLoaded base ivPacked 0xab b bLoaded bLive bAligned bPC
    (by decide +kernel) lengths (by decide +kernel) iv_steps_decode.2.2.1
  have cPC : c.rip = base + 0xc1 := by rw [pack.toLoaded.unique steps]; exact pcEnd
  have shuffleRead := (rip_load_info (off := 0xc1) (target := 0x3d0) shuffle cPC
    (by decide +kernel) aligned (by decide) (by decide +kernel)).1
  refine leftRead.append (rightRead.append ((pack.noData_bounded ?_).append
    (shuffleRead.append (finish.noData_bounded ?_))))
  · intro i member state
    simp only [ivPacked, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro i member state
    obtain rfl := List.mem_singleton.mp member
    rfl


theorem initial_state_trace_eq {base s t out other left right}
    (l : ObservedSteps base readInitialState s out left)
    (r : ObservedSteps base readInitialState t other right)
    (loaded : ImageLoaded base s)
    (rip : s.rip = base + 0x9b) (rip' : t.rip = base + 0x9b)
    (aligned : base.toNat % 16 = 0) (raxAligned : (s.regs.get .rax).toNat % 16 = 0)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    left = right := by
  change ObservedSteps base
    ([ripLoad .x1 0x43d 8] ++ [ripLoad .x2 0x445 8] ++ ivPacked ++ [ripLoad .x8 0x306 9] ++ [constantAddress]) s out left at l
  change ObservedSteps base
    ([ripLoad .x1 0x43d 8] ++ [ripLoad .x2 0x445 8] ++ ivPacked ++ [ripLoad .x8 0x306 9] ++ [constantAddress]) t other right at r
  simp only [List.append_assoc] at l r
  obtain ⟨a,lx,more,rfl,la,lrest⟩ := l.splitAt
  obtain ⟨b,ly,more,rfl,lb,lrest⟩ := lrest.splitAt
  obtain ⟨c,lz,more,rfl,lc,lrest⟩ := lrest.splitAt
  obtain ⟨d,lu,lv,rfl,ld,le⟩ := lrest.splitAt
  obtain ⟨e,rx,more,rfl,ra,rrest⟩ := r.splitAt
  obtain ⟨f,ry,more,rfl,rb,rrest⟩ := rrest.splitAt
  obtain ⟨g,rz,more,rfl,rc,rrest⟩ := rrest.splitAt
  obtain ⟨h,ru,rv,rfl,rd,re⟩ := rrest.splitAt
  have loadData (s t : Cpu) (reg : XmmReg) (disp : Val) (len : Nat) (pc : s.rip = t.rip) :
      accessTrace (ripLoad reg disp len) s = accessTrace (ripLoad reg disp len) t := by
    change some [(⟨false,s.rip + BitVec.ofNat 64 len + disp,16⟩ : Crypto.ARM64.Imported.DataAccess)] =
      some [(⟨false,t.rip + BitVec.ofNat 64 len + disp,16⟩ : Crypto.ARM64.Imported.DataAccess)]
    rw [pc]
  obtain ⟨_,aPC,_,aMem,aRegs⟩ :=
    rip_load_info (off := 0x9b) (target := 0x4e0) la rip (by decide +kernel) aligned (by decide) (by decide +kernel)
  obtain ⟨_,ePC,_,_,eRegs⟩ :=
    rip_load_info (off := 0x9b) (target := 0x4e0) ra rip' (by decide +kernel) aligned (by decide) (by decide +kernel)
  obtain ⟨_,bPC,bLive,bMem,bRegs⟩ :=
    rip_load_info (off := 0xa3) (target := 0x4f0) lb aPC (by decide +kernel) aligned (by decide) (by decide +kernel)
  obtain ⟨_,fPC,_,_,fRegs⟩ :=
    rip_load_info (off := 0xa3) (target := 0x4f0) rb ePC (by decide +kernel) aligned (by decide) (by decide +kernel)
  have packRule (i : Instr) (member : i ∈ ivPacked) (v : Cpu) (live : v.stopped = false) :
      (X86.step i v).rip = v.rip + BitVec.ofNat 64 i.len ∧
      (X86.step i v).regs.get .rsp = v.regs.get .rsp ∧ accessTrace i v = some [] := by
    simp only [ivPacked,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · rw [mov_register_step _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
    · rw [show X86.step ⟨.vbin .unpcklq .x1 .x2, 4⟩ v = _ from unpacks4 v .x1 .x2 false live]; exact ⟨rfl,rfl,rfl⟩
    · rw [show X86.step ⟨.vbin .unpckhq .x2 .x7, 4⟩ v = _ from unpacks4 v .x2 .x7 true live]; exact ⟨rfl,rfl,rfl⟩
    · rw [shuf5 _ _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
    · rw [shuf5 _ _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
  have aPub : a.rip = e.rip := aPC.trans ePC.symm
  have aSP : a.regs.get .rsp = e.regs.get .rsp := by rw [aRegs,eRegs,sp]
  have bPub : b.rip = f.rip := bPC.trans fPC.symm
  have bSP : b.regs.get .rsp = f.regs.get .rsp := by rw [bRegs,fRegs,aSP]
  obtain ⟨packEq,cPub,cSP⟩ := lc.straight_trace_eq rc packRule bPub bSP
  have bAligned : (b.regs.get .rax).toNat % 16 = 0 := by rw [bRegs,aRegs]; exact raxAligned
  have bLoaded := image_same loaded (bMem.trans aMem)
  have lengths : ∀ i ∈ ivPacked, 0 < i.len := by
    intro i member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show ivPacked.all (fun i => decide (0 < i.len)) = true by decide +kernel) i member)
  obtain ⟨steps,pcEnd⟩ := runLoaded base ivPacked 0xab b bLoaded bLive bAligned bPC
    (by decide +kernel) lengths (by decide +kernel) iv_steps_decode.2.2.1
  have cPC : c.rip = base + 0xc1 := by rw [lc.toLoaded.unique steps]; exact pcEnd
  have gPC := cPub.symm.trans cPC
  obtain ⟨_,dPC,_,_,dRegs⟩ :=
    rip_load_info (off := 0xc1) (target := 0x3d0) ld cPC (by decide +kernel) aligned (by decide) (by decide +kernel)
  obtain ⟨_,hPC,_,_,hRegs⟩ :=
    rip_load_info (off := 0xc1) (target := 0x3d0) rd gPC (by decide +kernel) aligned (by decide) (by decide +kernel)
  have finishInfo {v w e} (run : ObservedSteps base [constantAddress] v w e) :
      w.rip = v.rip + 7 ∧ w.regs.get .rsp = v.regs.get .rsp := by
    obtain ⟨live,ran⟩ := run.single_step
    rw [← ran,lea_step _ live]
    simp [Regs.get_set_ne]
  have dPub : d.rip = h.rip := dPC.trans hPC.symm
  have dSP : d.regs.get .rsp = h.regs.get .rsp := by rw [dRegs,hRegs,cSP]
  rw [la.single_trace_eq ra (rip.trans rip'.symm) sp aPub aSP (loadData _ _ _ _ _ (rip.trans rip'.symm)),
    lb.single_trace_eq rb aPub aSP bPub bSP (loadData _ _ _ _ _ aPub), packEq,
    ld.single_trace_eq rd cPub cSP dPub dSP (loadData _ _ _ _ _ cPub),
    le.single_trace_eq re dPub dSP (by rw [(finishInfo le).1,(finishInfo re).1,dPub])
      (by rw [(finishInfo le).2,(finishInfo re).2,dSP]) rfl]

end Crypto.X86_64.SHA
