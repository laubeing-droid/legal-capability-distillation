   
                                              

                                                           
                                                                           
                                                         
                        

         
                      
                                            
                             
                                                                     
                                                              
                           
                                                        
                                                  
                                                                                          
                                                               
                                

                                                
                                                                 
  

namespace LegalAnonymizer.Spec.DistillationBound

                                            
def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_sub_comm (a b : Int) : iabs (a - b) = iabs (b - a) := by
  unfold iabs; split <;> split <;> omega

theorem iabs_triangle (a b c : Int) : iabs (a - c) ≤ iabs (a - b) + iabs (b - c) := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_reverse_triangle (a b c : Int) : iabs (b - c) - iabs (a - b) ≤ iabs (a - c) := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_le_iff (x E : Int) : iabs x ≤ E ↔ -E ≤ x ∧ x ≤ E := by
  unfold iabs; split <;> omega

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
      simp [ha, hb, hab]
    · have hbn : 0 ≤ -b := by omega
      have hmul : 0 ≤ a * (-b) := Int.mul_nonneg ha hbn
      have hneg : -(a * b) = a * (-b) := (Int.mul_neg a b).symm
      by_cases hz : a * b = 0
      · have : a * (-b) = 0 := by omega
        simp [ha, hb, hz, this]
      · have hlt : ¬ (0 ≤ a * b) := by omega
        simp [ha, hb, hlt, hneg]
  · by_cases hb : 0 ≤ b
    · have han : 0 ≤ -a := by omega
      have hmul : 0 ≤ (-a) * b := Int.mul_nonneg han hb
      have hneg : -(a * b) = (-a) * b := (Int.neg_mul a b).symm
      by_cases hz : a * b = 0
      · have : (-a) * b = 0 := by omega
        simp [ha, hb, hz, this]
      · have hlt : ¬ (0 ≤ a * b) := by omega
        simp [ha, hb, hlt, hneg]
    · have han : 0 ≤ -a := by omega
      have hbn : 0 ≤ -b := by omega
      have hpos : 0 ≤ (-a) * (-b) := Int.mul_nonneg han hbn
      have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
      have hab : 0 ≤ a * b := heq ▸ hpos
      simp [ha, hb, hab, heq]

theorem iabs_mul_le {a b E C : Int} (_hC : 0 ≤ C) (ha : iabs a ≤ E) (hb : iabs b ≤ C) :
    iabs (a * b) ≤ C * E := by
  rw [iabs_mul]
  have h1 : iabs a * iabs b ≤ E * iabs b := Int.mul_le_mul_of_nonneg_right ha (iabs_nonneg b)
  have hE : 0 ≤ E := Int.le_trans (iabs_nonneg a) ha
  have h2 : E * iabs b ≤ E * C := Int.mul_le_mul_of_nonneg_left hb hE
  have h3 : E * C = C * E := Int.mul_comm E C
  omega

                                                                                       

                                                                   
def expBernScaled (S p : Int) (f : Bool → Int) : Int :=
  (S - p) * f false + p * f true

                                  
                                                   
                                                        
theorem brier_excess_identity_scaled (S p q : Int) :
    expBernScaled S p (fun y => (q - if y then S else 0) * (q - if y then S else 0)) -
    expBernScaled S p (fun y => (p - if y then S else 0) * (p - if y then S else 0)) =
      S * ((q - p) * (q - p)) := by
  unfold expBernScaled
  simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
  have a1 : (q - S) * (q - S) = q * q - S * q - S * q + S * S := by
    simp [Int.mul_sub, Int.mul_comm]; omega
  have a2 : (p - S) * (p - S) = p * p - S * p - S * p + S * S := by
    simp [Int.mul_sub, Int.mul_comm]; omega
  have a3 : (q - p) * (q - p) = q * q - p * q - p * q + p * p := by
    simp [Int.mul_sub, Int.mul_comm]; omega
  rw [a1, a2, a3]
  simp [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

                                         

                            
                                                                 
theorem distillation_pointwise_triangle (f pT pStar E_st epsT : Int)
    (hst : iabs (f - pT) ≤ E_st) (ht : iabs (pT - pStar) ≤ epsT) :
    iabs (f - pStar) ≤ E_st + epsT := by
  have htri := iabs_triangle f pT pStar
  omega

                                                                                
def listL1 : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => iabs (a - b) + listL1 as bs

                                      
                                                               
theorem listL1_triangle :
    ∀ (f pT pStar : List Int), f.length = pT.length → pT.length = pStar.length →
      listL1 f pStar ≤ listL1 f pT + listL1 pT pStar
  | [], [], [], _, _ => by simp [listL1]
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [listL1]
    have hhead := iabs_triangle a b c
    have htail := listL1_triangle as bs cs h1 h2
    omega
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

                                                                             

                                                                              
def predictedValueScaled (S q : Int) (reward : Bool → Bool → Int) (a : Bool) : Int :=
  expBernScaled S q (reward a)

def greedyAction (S q : Int) (reward : Bool → Bool → Int) : Bool :=
  if predictedValueScaled S q reward false ≤ predictedValueScaled S q reward true
  then true else false

theorem greedyAction_maximizes (S q : Int) (reward : Bool → Bool → Int) (a : Bool) :
    predictedValueScaled S q reward a ≤ predictedValueScaled S q reward (greedyAction S q reward) := by
  unfold greedyAction
  split
  · cases a
    · assumption
    · exact Int.le_refl _
  · cases a
    · exact Int.le_refl _
    · omega

                           
                                                               
                                                            
theorem distillation_payoff_error (S pStar pT q E_st epsT C : Int) (hC : 0 ≤ C)
    (reward : Bool → Bool → Int)
    (hst : iabs (q - pT) ≤ E_st) (ht : iabs (pT - pStar) ≤ epsT)
    (hsens : ∀ a, iabs (reward a true - reward a false) ≤ C) (a : Bool) :
    iabs (predictedValueScaled S pStar reward a - predictedValueScaled S q reward a) ≤
      C * (E_st + epsT) := by
  have herr : iabs (pStar - q) ≤ E_st + epsT := by
    rw [iabs_sub_comm]
    exact distillation_pointwise_triangle q pT pStar E_st epsT hst ht
  have hid : predictedValueScaled S pStar reward a - predictedValueScaled S q reward a =
      (pStar - q) * (reward a true - reward a false) := by
    unfold predictedValueScaled expBernScaled
    simp [Int.mul_sub, Int.mul_comm]
    omega
  rw [hid]
  exact iabs_mul_le hC herr (hsens a)

                                                                               
                                               
                                                         
theorem distillation_decision_regret (S pStar pT q E_st epsT C : Int) (hC : 0 ≤ C)
    (reward : Bool → Bool → Int)
    (hst : iabs (q - pT) ≤ E_st) (ht : iabs (pT - pStar) ≤ epsT)
    (hsens : ∀ a, iabs (reward a true - reward a false) ≤ C) (a : Bool) :
    predictedValueScaled S pStar reward a ≤
      predictedValueScaled S pStar reward (greedyAction S q reward) + 2 * C * (E_st + epsT) := by
  have ha := (iabs_le_iff _ _).mp (distillation_payoff_error S pStar pT q E_st epsT C hC reward hst ht hsens a)
  have hg := (iabs_le_iff _ _).mp (distillation_payoff_error S pStar pT q E_st epsT C hC reward hst ht hsens (greedyAction S q reward))
  have hopt := greedyAction_maximizes S q reward a
  have hassoc : 2 * C * (E_st + epsT) = 2 * (C * (E_st + epsT)) := Int.mul_assoc 2 C (E_st + epsT)
  rw [hassoc]
  omega

                                               

                           
                                                       
                                            
                                                             
theorem pure_silver_blindspot_floor (f pT pStar gamma eta : Int)
    (ht_blind : gamma ≤ iabs (pT - pStar))
    (hst_close : iabs (f - pT) ≤ eta) :
    gamma - eta ≤ iabs (f - pStar) := by
  have hrev := iabs_reverse_triangle f pT pStar
  omega

                                  
                                                         
                                              
                                                                    
                                        
                                                                   
theorem gold_mixture_shrinks_blindspot_bias (wSilver wGold pT pStar pMix : Int)
    (hws : 0 ≤ wSilver)
    (hmix : (wSilver + wGold) * pMix = wSilver * pT + wGold * pStar) :
    iabs ((wSilver + wGold) * pMix - (wSilver + wGold) * pStar) = wSilver * iabs (pT - pStar) := by
  have hdiff : (wSilver + wGold) * pMix - (wSilver + wGold) * pStar = wSilver * (pT - pStar) := by
    rw [hmix]
    simp [Int.add_mul, Int.mul_sub]
    omega
  rw [hdiff]
  unfold iabs
  by_cases hsign : pStar ≤ pT
  · have h0 : 0 ≤ pT - pStar := by omega
    have hmul : 0 ≤ wSilver * (pT - pStar) := Int.mul_nonneg hws h0
    simp [hsign, hmul]
  · have hneg : 0 ≤ -(pT - pStar) := by omega
    have hmul : 0 ≤ wSilver * -(pT - pStar) := Int.mul_nonneg hws hneg
    have hneg_eq : -(wSilver * (pT - pStar)) = wSilver * -(pT - pStar) := (Int.mul_neg wSilver (pT - pStar)).symm
    by_cases hzero : wSilver * (pT - pStar) = 0
    · have hmul0 : wSilver * -(pT - pStar) = 0 := by omega
      simp [hsign, hzero, hmul0]
    · have hlt : ¬ (0 ≤ wSilver * (pT - pStar)) := by omega
      simp [hsign, hlt, hneg_eq]

                                                                   

                                   
                                                              
                                                                                             
                                                        
                                                  
                                              
theorem finite_class_erm_soft_oracle {Θ : Type}
    (memTheta : Θ → Prop)
    (riskT empRiskT : Θ → Int)
    (thetaHat thetaStar : Θ) (r opt : Int)
    (hhat_mem : memTheta thetaHat)
    (hstar_mem : memTheta thetaStar)
    (huniform : ∀ θ, memTheta θ → iabs (riskT θ - empRiskT θ) ≤ r)
    (herm : empRiskT thetaHat ≤ empRiskT thetaStar + opt) :
    riskT thetaHat ≤ riskT thetaStar + 2 * r + opt := by
  have h1 := (iabs_le_iff _ _).mp (huniform thetaHat hhat_mem)
  have h2 := (iabs_le_iff _ _).mp (huniform thetaStar hstar_mem)
  omega

end LegalAnonymizer.Spec.DistillationBound

#print axioms LegalAnonymizer.Spec.DistillationBound.brier_excess_identity_scaled
#print axioms LegalAnonymizer.Spec.DistillationBound.distillation_pointwise_triangle
#print axioms LegalAnonymizer.Spec.DistillationBound.listL1_triangle
#print axioms LegalAnonymizer.Spec.DistillationBound.distillation_payoff_error
#print axioms LegalAnonymizer.Spec.DistillationBound.distillation_decision_regret
#print axioms LegalAnonymizer.Spec.DistillationBound.pure_silver_blindspot_floor
#print axioms LegalAnonymizer.Spec.DistillationBound.gold_mixture_shrinks_blindspot_bias
#print axioms LegalAnonymizer.Spec.DistillationBound.finite_class_erm_soft_oracle
