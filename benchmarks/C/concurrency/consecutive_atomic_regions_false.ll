; ModuleID = 'consecutive_atomic_regions_false.c'
source_filename = "consecutive_atomic_regions_false.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @a(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  call void @__VERIFIER_atomic_begin(), !dbg !22
  store i32 1, ptr @x, align 4, !dbg !23
  call void @__VERIFIER_atomic_end(), !dbg !24
  call void @__VERIFIER_atomic_begin(), !dbg !25
  store i32 0, ptr @x, align 4, !dbg !26
  call void @__VERIFIER_atomic_end(), !dbg !27
  ret ptr null, !dbg !28
}

declare void @__VERIFIER_atomic_begin() #1

declare void @__VERIFIER_atomic_end() #1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @b(ptr noundef %0) #0 !dbg !29 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !30, !DIExpression(), !31)
  %3 = load i32, ptr @x, align 4, !dbg !32
  %4 = icmp eq i32 %3, 1, !dbg !34
  br i1 %4, label %5, label %6, !dbg !35

5:                                                ; preds = %1
  call void @reach_error(), !dbg !36
  br label %6, !dbg !36

6:                                                ; preds = %5, %1
  ret ptr null, !dbg !37
}

declare void @reach_error() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !38 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !41, !DIExpression(), !45)
    #dbg_declare(ptr %3, !46, !DIExpression(), !47)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @a, ptr noundef null) #3, !dbg !48
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @b, ptr noundef null) #3, !dbg !49
  %6 = load i32, ptr %2, align 4, !dbg !50
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !51
  %8 = load i32, ptr %3, align 4, !dbg !52
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !53
  ret i32 0, !dbg !54
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 8, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "consecutive_atomic_regions_false.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "15f89557c14bf47666bd7f637496c48a")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "a", scope: !3, file: !3, line: 9, type: !16, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "p", arg: 1, scope: !15, file: !3, line: 9, type: !18)
!21 = !DILocation(line: 9, column: 15, scope: !15)
!22 = !DILocation(line: 10, column: 3, scope: !15)
!23 = !DILocation(line: 11, column: 5, scope: !15)
!24 = !DILocation(line: 12, column: 3, scope: !15)
!25 = !DILocation(line: 13, column: 3, scope: !15)
!26 = !DILocation(line: 14, column: 5, scope: !15)
!27 = !DILocation(line: 15, column: 3, scope: !15)
!28 = !DILocation(line: 16, column: 3, scope: !15)
!29 = distinct !DISubprogram(name: "b", scope: !3, file: !3, line: 18, type: !16, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!30 = !DILocalVariable(name: "p", arg: 1, scope: !29, file: !3, line: 18, type: !18)
!31 = !DILocation(line: 18, column: 15, scope: !29)
!32 = !DILocation(line: 18, column: 24, scope: !33)
!33 = distinct !DILexicalBlock(scope: !29, file: !3, line: 18, column: 24)
!34 = !DILocation(line: 18, column: 26, scope: !33)
!35 = !DILocation(line: 18, column: 24, scope: !29)
!36 = !DILocation(line: 18, column: 32, scope: !33)
!37 = !DILocation(line: 18, column: 47, scope: !29)
!38 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 19, type: !39, scopeLine: 19, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!39 = !DISubroutineType(types: !40)
!40 = !{!5}
!41 = !DILocalVariable(name: "t1", scope: !38, file: !3, line: 20, type: !42)
!42 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !43, line: 27, baseType: !44)
!43 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!44 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!45 = !DILocation(line: 20, column: 13, scope: !38)
!46 = !DILocalVariable(name: "t2", scope: !38, file: !3, line: 20, type: !42)
!47 = !DILocation(line: 20, column: 17, scope: !38)
!48 = !DILocation(line: 21, column: 3, scope: !38)
!49 = !DILocation(line: 22, column: 3, scope: !38)
!50 = !DILocation(line: 23, column: 16, scope: !38)
!51 = !DILocation(line: 23, column: 3, scope: !38)
!52 = !DILocation(line: 24, column: 16, scope: !38)
!53 = !DILocation(line: 24, column: 3, scope: !38)
!54 = !DILocation(line: 25, column: 3, scope: !38)
