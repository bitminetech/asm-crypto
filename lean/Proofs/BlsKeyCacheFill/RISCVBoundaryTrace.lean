import Proofs.BlsKeyCacheFill.RISCVTrace
import Proofs.BlsKeyCacheFill.RISCVExit
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (checkFragment fetch_head)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.BlsKeyCacheFill.Image (riscvInstructions)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_data savedOffset frameSlotAddress frame_slot_registers)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def dataEvents : List Op → CPU → List Access
  | [], _ => []
  | head :: tail, s => (head.accesses s).drop 1 ++ dataEvents tail (head.step s)

private theorem fixed_arity (op : Op) (s t : CPU) :
    ((op.accesses s).drop 1).length = ((op.accesses t).drop 1).length := by
  cases op with
  | shiftRight => rfl
  | core op =>
    cases op with
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    | core op =>
      cases op with
      | mul | sltu => rfl
      | core op =>
        cases op with
        | addImmediateWord => rfl
        | core instr =>
          cases instr with
          | sub | lui | jal => rfl
          | scalar i => rcases i with ⟨i, _⟩; cases i <;> rfl

theorem fragment_public {entry : CPU} {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment (imagesAt entry) .main off ops = true) (pc : s.pc = t.pc)
    (data : dataEvents ops s = dataEvents ops t) : observations ops s = observations ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    have flat : (i.accesses s).drop 1 ++ dataEvents tail (i.step s) =
        (i.accesses t).drop 1 ++ dataEvents tail (i.step t) := data
    obtain ⟨same, after⟩ := List.append_inj flat (fixed_arity i s t)
    have head : i.accesses s = i.accesses t := by
      calc
        _ = .fetch s.pc i.width :: (i.accesses s).drop 1 := fetch_head i s
        _ = .fetch t.pc i.width :: (i.accesses t).drop 1 := by rw [pc, same]
        _ = _ := (fetch_head i t).symm
    cases tail with
    | nil => exact congrArg (· :: []) head
    | cons j rest =>
      have straight : i.linear = true := by simpa using checked.1.2
      have next : (i.step s).pc = (i.step t).pc := by rw [i.linear_pc straight s, i.linear_pc straight t, pc]
      exact congrArg₂ List.cons head (ih checked.2 next after)

private theorem lift_data (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    dataEvents (liftPoly ops) s = Crypto.Poly1305.RISCV64.dataEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change (op.accesses s).drop 1 ++ dataEvents (liftPoly ops) (op.step s) =
      (op.accesses s).drop 1 ++ Crypto.Poly1305.RISCV64.dataEvents ops (op.step s)
    rw [ih]

private theorem restore_data (slots : List FrameSlot) (valid : ∀ slot ∈ slots, slot.register ≠ 2#5) (s : CPU) :
    Crypto.Poly1305.RISCV64.dataEvents
      ((slots.map fun slot => Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset 144 slot)) 2) ++
        [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 256#64) 2,
         Crypto.Poly1305.RISCV64.scalar .ret 2]) s =
      slots.map (fun slot => Access.read (frameSlotAddress 144 s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let next := (s.advance 2).put slot.register (s.mem.read64 (frameSlotAddress 144 s slot))
    have restValid (other : FrameSlot) (hit : other ∈ rest) : other.register ≠ 2#5 :=
      valid other (List.mem_cons_of_mem _ hit)
    change Access.read (frameSlotAddress 144 s slot) .double ::
      Crypto.Poly1305.RISCV64.dataEvents
        ((rest.map fun other => Crypto.Poly1305.RISCV64.scalar
          (.load .double other.register 2#5 (savedOffset 144 other)) 2) ++
          [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 256#64) 2,
           Crypto.Poly1305.RISCV64.scalar .ret 2]) next =
      Access.read (frameSlotAddress 144 s slot) .double ::
        rest.map (fun other => Access.read (frameSlotAddress 144 s other) .double)
    rw [ih restValid next]
    have stack : next.reg 2#5 = s.reg 2#5 := by
      unfold next
      simp [Crypto.RISCV64.reg_put, Ne.symm (valid slot List.mem_cons_self)]
    simp only [frameSlotAddress, stack]

private def traceImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

private theorem parts (entry : CPU) :
    checkFragment (imagesAt entry) .main 0 saveCode = true ∧
    checkFragment (imagesAt entry) .main 220 leaveFrame = true := by
  change checkFragment traceImages .main 0 saveCode = true ∧
    checkFragment traceImages .main 220 leaveFrame = true
  decide +kernel

theorem save_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations saveCode s = observations saveCode t := by
  apply fragment_public (parts s).1 pc
  rw [saveCode,lift_data,lift_data,caller_enter_data,caller_enter_data]
  simp only [Crypto.Poly1305.RISCV64.reservedStack,stack]

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations leaveFrame s = observations leaveFrame t := by
  apply fragment_public (parts s).2 pc
  rw [restore_bytes]
  rw [lift_data, lift_data]
  have valid (slot : FrameSlot) (h : slot ∈ frameSlots) := (frame_slot_registers slot h).2
  change _ = _
  unfold callerLeave
  rw [restore_data _ valid, restore_data _ valid]
  simp only [frameSlotAddress, stack]

variable {s t : CPU}

theorem restore_public (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations restore s = observations restore t := by
  have eq : observations success s = observations success t := by
    change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
    rw [pc]
  have p : (zeroed s).pc = (zeroed t).pc := by rw [zero_effect,zero_effect];simp [CPU.put,CPU.advance,pc]
  have q : (zeroed s).reg 2#5 = (zeroed t).reg 2#5 := by
    rw [zero_effect,zero_effect,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_put]
    exact stack
  rw [restore_split,obs_append,obs_append,eq]
  exact congrArg _ (leave_public p q)

theorem initial_public (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) (eq : request s = request t) :
    observations capture s = observations capture t := by
  have a := save_effect s
  have b := save_effect t
  have first : s.reg 11#5 = t.reg 11#5 := congrArg (fun r => r.args.firstPtr) eq
  have count : s.reg 12#5 = t.reg 12#5 := congrArg (fun r => r.args.countPtr) eq
  have cache : s.reg 13#5 = t.reg 13#5 := congrArg (fun r => r.args.cache) eq
  have p := pointers_public (s := saved s) (t := saved t)
    (by rw [a.pc,b.pc,pc]) (by rw [a.output,b.output,first])
    (by rw [a.shared,b.shared,count]) (by rw [a.dest,b.dest,cache])
  have q := sumGate_public (s := reserved s) (t := reserved t)
    ((initial_effect s).pc.trans ((congrArg (· + 46#64) pc).trans (initial_effect t).pc.symm))
  rw [capture_bytes,obs_append,obs_append,obs_append,obs_append,save_public pc stack]
  exact congrArg₂ List.append (congrArg _ p) q

theorem start_values (s : CPU) (intact : Request.read (savedMemory s) (args s) = request s) :
    (reserved s).reg 18#5 = BitVec.ofNat 64 (request s).first ∧
    (reserved s).reg 20#5 = BitVec.ofNat 64 (request s).first + BitVec.ofNat 64 (request s).count ∧
    (reserved s).reg 5#5 = BitVec.ofNat 64 (request s).capacity := by
  have a : Initialized s (reserved s) := initial_effect s
  change (reserved s).reg 18 = _ ∧ (reserved s).reg 20 = _ ∧ (reserved s).reg 5 = _
  rw [a.first,a.bound,a.capacity,←intact]
  simp [Request.read,args,savedMemory]

theorem begin_public (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) (eq : request s = request t)
    (left : Request.read (savedMemory s) (args s) = request s)
    (right : Request.read (savedMemory t) (args t) = request t) :
    beginTrace s = beginTrace t := by
  obtain ⟨x,y,z⟩ := start_values s left
  obtain ⟨u,v,w⟩ := start_values t right
  have ca : carry s ↔ carry t := by unfold carry;rw [x,y,u,v,eq]
  have wi : within s ↔ within t := by unfold within;rw [y,z,v,w,eq]
  have p : (reserved s).pc = (reserved t).pc :=
    (initial_effect s).pc.trans ((congrArg (· + 46#64) pc).trans (initial_effect t).pc.symm)
  have a : (captured s).pc = (captured t).pc := by
    rw [captured_eq,captured_eq];simp only [CPU.advance,p,ca]
  have changed (v : CPU) : (captured v).reg 20#5 ≤ (captured v).reg 5#5 ↔ within v := by
    simp only [captured_eq,Crypto.RISCV64.reg_advance,within]
  have b : (counted s).pc = (counted t).pc := by
    simp only [counted,compare_pc,CPU.advance,changed,wi,a]
  rw [beginTrace,beginTrace,initial_public pc stack eq,clipEnd_public a,compareCount_public a,clipEnd_public b]
  simp only [ca,wi]

theorem begin_bound (s : CPU) : (beginTrace s).length ≤ 23 := by
  unfold beginTrace
  split <;> try split
  all_goals simp only [List.length_append,List.length_nil,ops_length] <;> decide +kernel

end Crypto.BlsKeyCacheFill.RISCV64
